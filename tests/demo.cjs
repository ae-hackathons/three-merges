const {four,example,plans,play,options}=require('../engine.js'),assert=require('node:assert/strict')
for(const [key,gains] of [['seven',[4,2,1]],['twelve',[4,4,4]],['nine',[4,2,2,1]],['sixteen',[4,4,4,4]]]){
 const input=gains.length===4?four:example;const r=play(input,[],plans[key])
 assert.deepEqual(r.trace.map(t=>t.best),gains)
 assert.deepEqual(r.trace.map(t=>t.op.left+t.op.right),plans[key])
 assert.equal(r.cap,4*gains.length)
 for(const t of r.trace){
   assert.equal(t.out.map(x=>r.names.get(x)).join(''),input)
   assert.equal(t.text.length-t.out.length,t.best)
 }
}
assert.equal(options([...('xxx')])[0].indices.length,1)
assert.equal(play('aaaaaa').total,5)
assert.equal(play('aaa').total,2)
assert.equal(play('a').total,0)
console.log('Four extremal runs, text recovery, self pairs, and short strings passed.')
