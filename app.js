'use strict'
const $=id=>document.getElementById(id)
const el=(tag,text,cls)=>{const e=document.createElement(tag);e.textContent=text;if(cls)e.className=cls;return e}
let word,choices,guide
function show(){
 const r=play(word,choices,guide),isExample=word===example
 $('big').textContent=r.total+' saved'
 $('details').textContent=word.length+' starting tokens, '+(word.length-r.total)+' left. '+(isExample?'The best possible saving is 12.':'The proof bounds the best saving by '+Math.min(word.length-1,r.cap)+'.')
 $('rounds').replaceChildren()
 for(const [j,t] of r.trace.entries()){
   const row=el('div','','round'), head=el('div','','line'), sel=el('select')
   head.append(el('b','Round '+(j+1)))
   sel.setAttribute('aria-label','Tied pairs for round '+(j+1))
   for(const x of t.ties)sel.add(new Option(r.names.get(x.left)+' + '+r.names.get(x.right),x.id,false,t.op===x))
   sel.disabled=t.ties.length===1
   sel.onchange=()=>{choices=[...r.trace.slice(0,j).map(w=>w.op.id),sel.value];guide=[];show();$('rounds').querySelectorAll('select')[j].focus({preventScroll:true})}
   head.append(sel,el('span',t.best+' saved'),el('span',t.ties.length===1?'Only best pair':t.ties.length+' tied pairs','dim'))
   row.append(head)
   const block=el('div','','strip')
   t.text.forEach((v,i)=>block.append(el('span',r.names.get(v),t.op.indices.includes(i)?'l':t.op.indices.includes(i-1)?'r':'')))
   row.append(block)
   $('rounds').append(row)
 }
 const end=el('div','','strip end')
 for(const v of r.trace.at(-1).out)end.append(el('span',r.names.get(v)))
 $('rounds').append(el('b','Final tokens'),end)
 const U=isExample?12:Math.min(r.cap,word.length-1)
 $('ineq').textContent='7 × '+U+' '+(7*U===12*r.total?'=':'≤')+' 12 × '+r.total
 $('what').textContent=(isExample?'The second preset proves that 12 is achievable. No rule can save more than four on this input, so 12 is optimal. ':'This uses an upper bound on the best saving. The exact optimum for custom text may be smaller. ')+'This run saves '+[r.a,r.b,r.c].join(' + ')+' = '+r.total+'.'
 for(const key of ['seven','twelve'])$(key).setAttribute('aria-pressed',String(guide===plans[key]))
}
function reset(w,g=[]){word=w;guide=g;choices=[];$('custom').hidden=true;show()}
for(const k of ['seven','twelve'])$(k).onclick=()=>reset(example,plans[k])
$('edit').onclick=()=>{$('custom').hidden=false;$('input').focus()}
$('custom').onsubmit=e=>{e.preventDefault();reset($('input').value)}
reset(example,plans.seven)
