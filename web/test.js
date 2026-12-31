// Tests for checker.js.  Run with:  node web/test.js
const TC = require('./checker.js');
const at=a=>({k:'atom',a}), non=p=>({k:'non',p}), al=p=>({k:'aliud',p}), et=(p,q)=>({k:'et',p,q}), vel=(p,q)=>({k:'vel',p,q});
const olim=p=>({k:'olim',p}), fut=p=>({k:'fut',p}), poss=p=>({k:'poss',p}), nec=p=>al(poss(al(p))), imp=p=>al(poss(p));
const A=(s,p)=>({k:'A',s,p}),E=(s,p)=>({k:'E',s,p}),I=(s,p)=>({k:'I',s,p}),O=(s,p)=>({k:'O',s,p});
const neg=p=>({k:'neg',p}), pet=(p,q)=>({k:'et',p,q}), pvel=(p,q)=>({k:'vel',p,q}), si=(p,q)=>({k:'si',p,q}), pposs=p=>({k:'poss',p}), polim=p=>({k:'olim',p});
const pnec=p=>neg(pposs(neg(p)));
const tantum=(S,P)=>pet(I(S,P),E(al(S),P)), praeter=(S,X,P)=>pet(A(et(S,al(X)),P),pet(A(X,S),E(X,P)));
const quia=(R,P)=>si(I(R,R),A(R,P)), inq=(S,R,P)=>pet(A(S,P),pet(A(S,R),pet(A(R,P),quia(R,P))));
const fuit=(S,P)=>I(vel(S,olim(S)),olim(P));
const S=at(0),M=at(1),P=at(2), F={A,E,I,O};
const figs=[[[M,P],[S,M]],[[P,M],[S,M]],[[M,P],[M,S]],[[P,M],[M,S]]];let n=0,unk=0;
figs.forEach(fg=>{for(const a of 'AEIO')for(const b of 'AEIO')for(const c of 'AEIO'){const r=TC.check([F[a](...fg[0]),F[b](...fg[1])],F[c](S,P)); if(r.verdict==='valid')n++; if(r.verdict==='unknown')unk++;}});
console.log('moods valid',n,'unknown',unk);
const phi=I(S,P), psi=I(M,M);
const cases=[
 ['V',[pnec(phi)],pposs(phi)],['V',[pnec(phi),neg(pposs(phi))],phi],['V',[neg(pposs(phi))],pposs(neg(phi))],
 ['V',[A(S,nec(P))],I(S,poss(P))],['V',[E(S,poss(P))],O(S,nec(P))],['V',[A(S,nec(P))],neg(I(S,imp(P)))],
 ['V',[A(S,nec(P)),E(S,poss(P))],neg(phi)],['V',[A(S,nec(P))],A(S,P)],['V',[I(S,imp(P))],O(S,P)],
 ['I',[pposs(phi)],pnec(phi)],['I',[pposs(phi)],phi],['I',[A(S,poss(P))],A(S,nec(P))],['I',[I(S,poss(P))],I(S,P)],
 ['I',[pet(pposs(phi),pposs(psi))],pposs(pet(phi,psi))],
 ['V',[I(et(S,olim(M)),P)],pet(I(S,P),I(olim(M),P))],['V',[polim(I(et(S,M),P))],fuit(et(S,M),P)],
 ['V',[A(et(S,poss(M)),P),I(S,M)],I(S,P)],['I',[I(et(S,olim(M)),P)],I(et(S,M),P)],['I',[fuit(et(S,M),P)],I(S,P)],
 ['V',[tantum(S,P)],I(S,P)],['V',[tantum(S,P)],A(P,S)],['I',[tantum(S,P)],A(S,P)],['V',[tantum(S,P)],E(al(S),P)],
 ['V',[praeter(S,M,P)],E(M,P)],['I',[praeter(S,M,P)],A(S,P)],['V',[inq(S,M,P)],A(S,P)],['I',[A(S,P),A(S,M),A(M,P)],inq(S,M,P)],
 ['I',[E(S,P),I(S,S)],A(S,non(P))],['V',[A(S,non(P))],E(S,P)],['V',[E(S,P),A(S,non(non(S)))],A(S,non(P))],
 ['V',[pnec(A(S,P))],A(S,P)],['I',[pnec(A(S,S))],A(S,nec(S))],['I',[I(S,poss(non(S)))],pposs(I(S,non(S)))],
 ['V',[phi],I(S,poss(P))],['I',[I(S,poss(P))],phi],['V',[A(S,nec(P)),A(M,nec(S))],A(M,nec(P))],
 ['V',[pnec(A(M,P)),pnec(A(S,M))],pnec(A(S,P))],['V',[polim(phi)],pposs(phi)],['I',[pposs(phi)],polim(phi)],
];
let bad=0;cases.forEach((c,i)=>{const t0=Date.now();const r=TC.check(c[1],c[2]);const want=c[0]==='V'?'valid':'invalid';
 if(r.verdict!==want){bad++;console.log('MISMATCH',i,want,r.verdict,r.steps);} if(Date.now()-t0>300)console.log('slow',i,Date.now()-t0,'ms',r.steps);
});
console.log('cases',cases.length,'mismatches',bad);
// singular terms: the expository syllogism (JST III.8) holds only where the middle is singular
const sg=[
 ['V',[I(M,P),I(M,S)],I(S,P),[1]],['I',[I(M,P),I(M,S)],I(S,P),[]],
 ['V',[O(M,P),I(M,S)],O(S,P),[1]],['V',[I(M,P),I(S,M)],I(S,P),[1]],['V',[I(P,M),I(S,M)],I(S,P),[1]],
 ['I',[I(M,P),O(M,S)],O(S,P),[1]],['V',[I(S,P)],A(S,P),[0]],['I',[I(S,P)],A(S,P),[]],
 ['I',[I(S,M),I(P,M)],I(S,P),[0,2]],['V',[I(S,M),A(M,P)],I(S,P),[0]],['V',[I(S,poss(P))],A(S,poss(P)),[0]],
 ['V',[polim(I(S,P)),I(S,S)],I(S,olim(P)),[0]],['I',[polim(I(S,P)),I(S,S)],I(S,olim(P)),[]],
];
sg.forEach((c,i)=>{const r=TC.check(c[1],c[2],{singular:c[3]});const want=c[0]==='V'?'valid':'invalid';
 if(r.verdict!==want){bad++;console.log('MISMATCH singular',i,want,r.verdict);}});
console.log('singular cases',sg.length);
// abstract terms and being: term 0 Socrates, 1 white, 2 man
{
  const a = n => ({ k: 'atom', a: n }), ab = n => ({ k: 'abs', a: n }), de = (n, s) => ({ k: 'absDe', a: n, s: s }), ens = s => ({ k: 'ens', s: s });
  const I = (s, p) => ({ k: 'I', s, p }), A = (s, p) => ({ k: 'A', s, p }), E = (s, p) => ({ k: 'E', s, p }), all = { k: 'vel', p: a(1), q: { k: 'aliud', p: a(1) } };
  const fm = [
    ['V', [I(a(0), a(1))], I(de(1, a(0)), ens('rationis'))],            // Socrates is white, so his whiteness is
    ['V', [I(de(1, a(0)), ens('rationis'))], I(a(0), a(1))],            // and conversely: the inherence principle
    ['V', [I(ab(1), ens('rationis'))], I(all, a(1))],                   // some whiteness is, so something is white
    ['V', [I(a(0), a(1))], I(all, ens('rationis'))],                    // something is white, so something is
    ['V', [I(a(0), ens('primarius'))], I(a(0), ens('realis'))],         // what subsists is real
    ['V', [I(a(0), ens('realis'))], I(a(0), ens('rationis'))],          // what is real is
    ['V', [A(a(0), a(1)), A(ab(1), ens('realis'))], I(de(1, a(0)), ens('realis'))],
    ['V', [I(a(0), a(1))], I(de(1, a(0)), ab(1))],
    ['V', [E(all, { k: 'non', p: { k: 'et', p: a(1), q: { k: 'aliud', p: a(1) } } })], E(a(0), a(1))],      // if nothing is, nothing is white
    ['I', [I(a(0), a(2))], I(a(2), ab(2))],                             // a man is not thereby a humanity
    ['I', [I(a(0), a(1))], I(a(0), ens('rationis'))],
    ['I', [I(a(0), ens('rationis'))], I(a(0), ens('realis'))],          // not all that is, is real
    ['I', [I(ab(1), ens('realis'))], I(ab(1), ens('primarius'))],       // a real form need not subsist
    ['I', [I(a(0), a(1)), I(a(2), a(1))], I(de(1, a(0)), de(1, a(2)))]  // two white things, two whitenesses
  ];
  fm.forEach((c, i) => { const r = TC.check(c[1], c[2]), want = c[0] === 'V' ? 'valid' : 'invalid';
    if (r.verdict !== want || (r.model && !TC.sound(r.model))) { bad++; console.log('MISMATCH forms', i, want, r.verdict); } });
  console.log('abstract terms and being', fm.length);
  // assumptions: a term essential, or simple.  0 Socrates, 1 man, 2 God
  const ol = p => ({ k: 'olim', p: p });
  const as = [
    ['V', [I(a(0), a(1)), I(a(0), ol(ens('realis')))], I(a(0), ol(a(1))), { singular: [0], essential: [1] }],      // what was real and is a man, was a man
    ['I', [I(a(0), a(1)), I(a(0), ol(ens('realis')))], I(a(0), ol(a(1))), { singular: [0] }],
    ['I', [I(a(0), a(1)), I(a(0), ol(ens('rationis')))], I(a(0), ol(a(1))), { singular: [0], essential: [1] }],     // only of what was real
    ['V', [I(a(0), a(1)), I(a(0), ens('realis'))], I(de(1, a(0)), ens('realis')), { singular: [0], essential: [1] }],
    ['I', [I(a(0), a(1)), I(a(0), ens('realis'))], I(de(1, a(0)), ens('realis')), { singular: [0] }],
    ['I', [I(a(1), a(1))], I(a(1), ab(1)), { essential: [1] }],                                                     // essential is not simple
    ['V', [I(a(2), ens('rationis'))], A(a(2), ab(2)), { simple: [2] }],                                             // God is deity
    ['I', [I(a(2), ens('rationis'))], A(a(2), ab(2)), {}],
    ['V', [I(a(2), ens('rationis'))], I(a(2), ens('realis')), { simple: [2] }],
    ['V', [I(ab(2), a(2))], I(a(2), ens('realis')), { simple: [2] }],
    ['I', [I(a(2), ens('rationis'))], I(a(2), ens('primarius')), { simple: [2] }]
  ];
  as.forEach((c, i) => { const r = TC.check(c[1], c[2], c[3]), want = c[0] === 'V' ? 'valid' : 'invalid';
    if (r.verdict !== want) { bad++; console.log('MISMATCH assumptions', i, want, r.verdict); } });
  console.log('essential and simple', as.length);
}
if (n !== 24 || unk || bad) { console.log('FAILED'); process.exit(1); } else console.log('ok');
