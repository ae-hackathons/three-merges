const {example,plans,play,options}=require('../engine.js'),assert=require('node:assert/strict')
for(const [key,gains] of [['seven',[4,2,1]],['twelve',[4,4,4]]]){
 const r=play(example,[],plans[key])
 assert.deepEqual(r.trace.map(t=>t.best),gains)
 assert.deepEqual(r.trace.map(t=>t.op.left+t.op.right),plans[key])
 assert.equal(r.cap,12)
 for(const t of r.trace){
   assert.equal(t.out.map(x=>r.names.get(x)).join(''),example)
   assert.equal(t.text.length-t.out.length,t.best)
 }
}
assert.equal(options([...('xxx')])[0].indices.length,1)
assert.equal(play('aaaaaa').total,5)
assert.equal(play('aaa').total,2)
assert.equal(play('a').total,0)
console.log('Both extremal runs, text recovery, self pairs, and short strings passed.')
