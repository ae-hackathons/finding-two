const run=require('./search.js'), assert=require('node:assert/strict')
const n=7
let trials=0, max=0
for(let mask=0; mask<2**n; mask++) for(let lie=0;lie<=(n===15?8:0);lie++){
  const {result,steps}=run(mask,lie)
  const hits=Array.from({length:n},(_,i)=>i+1).filter(i=>mask&(1<<(i-1)))
  assert.equal(new Set(result).size,Math.min(n===15?1:2,hits.length))
  assert(result.every(i=>hits.includes(i)))
  steps.forEach(([pool,reply,flip],j)=>{
    const ids=pool.includes('–')?Array.from({length:16-parseInt(pool)},(_,k)=>parseInt(pool)+k):pool.split(', ').map(Number)
    assert.equal(flip,j+1===lie)
    assert.equal(reply,hits.some(i=>ids.includes(i))!==flip)
  })
  max=Math.max(max,steps.length)
  trials++
}
assert.equal(max,n===15?8:6)
console.log(trials,'cases passed. Worst depth',max)
