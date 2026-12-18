// Find a good item or the dummy 0. The second pass excludes the first hit.
function run(mask) {
  const result=[], steps=[]
  for (let pass=0;pass<2;pass++) {
    let live=Array.from({length:8},(_,i)=>i).filter(i=>!result.includes(i))
    while(live.length>1) {
      const cut=Math.ceil(live.length/2), pool=live.slice(cut)
      const yes=pool.some(i=>mask&(1<<(i-1)))
      steps.push([pool.join(', '),yes,false])
      live=yes?pool:live.slice(0,cut)
    }
    if(!live[0]) break
    result.push(live[0])
  }
  return {result,steps}
}
if(typeof module!=='undefined') module.exports=run
