"""Compare a direct world-by-world search with the symbolic Lean solver."""
from functools import lru_cache
from pathlib import Path
import subprocess

def direct(n,g,t):
    @lru_cache(None)
    def can(worlds,d):
        common=(1<<n)-1
        sizes=set()
        for s,_ in worlds:
            common &= s
            sizes.add(s.bit_count())
        if common.bit_count()>=g or (len(sizes)==1 and min(sizes)<g):
            return True
        if not d: return False
        for q in range(1<<n):
            def branch(y):
                return tuple((s,b-(bool(q&s)!=y)) for s,b in worlds if b or bool(q&s)==y)
            if all(can(branch(y),d-1) for y in (True,False)):
                return True
        return False
    return next(d for d in range(n*(2*t+1)+1)
                if can(tuple((s,t) for s in range(1<<n)),d))

if __name__=='__main__':
    import sys
    cases=[(n,g,t) for t in range(2) for n in range(3 if t else 5) for g in range(n+2)]
    lean=Path('Tiny.lean')
    expected='import Solver\nopen Audit Finset\n'+''.join(
        f'#eval optimum (range {n}) {g} {t}\n' for n,g,t in cases)
    assert lean.read_text()==expected
    result=subprocess.check_output(sys.argv[1:]+[str(lean)],text=True)
    actual=list(map(int,result.split()))
    assert len(cases)==len(actual)
    for c,v in zip(cases,actual):
        a=direct(*c)
        assert a==v,(c,v,a)
        print(*c,v)
    print(len(cases),'independent comparisons passed (n, target, lies, optimum)')
