'use strict'
const example = 'bxxabxxaxaba1bababxbx3xa4ba'
const four = 'abca0acba1abbaab2accaac3baabba4caacca'
const plans = {nine:['aa','bb','cc','ab'], sixteen:['ab','ac','ba','ca'],seven:['ab','xx','ba'], twelve:['ba','bx','xa']}
function options(tokens) {
  const seen=new Map()
  for(let i=0;i+1<tokens.length;i++){
    const left=tokens[i],right=tokens[i+1],id=JSON.stringify([left,right])
    if(!seen.has(id))seen.set(id,{left,right,id,indices:[]})
    const hits=seen.get(id).indices
    if(!hits.length || hits[hits.length-1]+1<i)hits.push(i)
  }
  return Array.from(seen.values()).sort((a,b)=>b.indices.length-a.indices.length)
}
function apply(tokens,op,names){
  let fresh='#'; while(names.has(fresh))fresh+='*'
  const out=[]
  for(let i=0;i<tokens.length;i++){
    if(op.indices.includes(i)){out.push(fresh);i++}
    else out.push(tokens[i])
  }
  return {out,fresh}
}
function play(word,choices=[],guide=[],budget=guide.length||3){
  let text=Array.from(word),trace=[],names=new Map(text.map(t=>[t,t]))
  for(let j=0;j<budget&&text.length>1;j++){
    const opts=options(text), best=opts[0].indices.length
    const ties=opts.filter(o=>o.indices.length===best)
    const op=ties.find(o=>o.id===choices[j])||ties.find(o=>o.left+o.right===guide[j])||ties[0]
    const {out,fresh}=apply(text,op,names)
    names.set(fresh,names.get(op.left)+names.get(op.right))
    trace.push({text,op,ties,best,out,fresh})
    text=out
  }
  const [a=0,b=0,c=0,d=0]=trace.map(t=>t.best)
  const total=a+b+c+d
  const cap=budget===4?Math.min(4*a,Math.floor(16*total/9)):Math.min(3*a,a+2*Math.min(2*b,b+2*c))
  return {trace,names,a,b,c,d,total,cap}
}
if(typeof module!=='undefined')module.exports={four,example,plans,play,options}
