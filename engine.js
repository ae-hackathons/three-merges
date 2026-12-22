'use strict'
const example = 'bxxabxxaxaba1bababxbx3xa4ba'
const plans = {seven:['ab','xx','ba'], twelve:['ba','bx','xa']}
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
function play(word,choices=[],guide=[]){
  let text=Array.from(word),trace=[],names=new Map(text.map(t=>[t,t]))
  for(let j=0;j<3&&text.length>1;j++){
    const opts=options(text), best=opts[0].indices.length
    const ties=opts.filter(o=>o.indices.length===best)
    const op=ties.find(o=>o.id===choices[j])||ties.find(o=>o.left+o.right===guide[j])||ties[0]
    const {out,fresh}=apply(text,op,names)
    names.set(fresh,names.get(op.left)+names.get(op.right))
    trace.push({text,op,ties,best,out,fresh})
    text=out
  }
  const [a=0,b=0,c=0]=trace.map(t=>t.best)
  return {trace,names,a,b,c,total:a+b+c,cap:Math.min(3*a,a+2*Math.min(2*b,b+2*c))}
}
if(typeof module!=='undefined')module.exports={example,plans,play,options}
