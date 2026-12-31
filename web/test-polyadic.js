// Tests for the polyadic part of checker.js.  Run with:  node web/test-polyadic.js
const TC = require('./checker.js');
const at = a => ({ k: 'atom', a }), x = { v: 0 }, y = { v: 1 }, c = n => ({ c: n });
const pr = (t, P) => ({ k: 'pr', t, P }), r = (R, ...args) => ({ k: 'r', R, args }), id = (a, b) => ({ k: 'id', a, b });
const q = (v, A, B) => ({ k: 'q', x: v, A, B }), neg = p => ({ k: 'neg', p }), et = (p, q2) => ({ k: 'et', p, q: q2 });
const all = (v, A, B) => neg(q(v, A, neg(B))), iota = (v, A, B) => ({ k: 'iota', x: v, A, B }), imp = (p, q2) => ({ k: 'imp', p, q: q2 });
const res = v => id({ v }, { v }), some = (v, B) => q(v, res(v), B), every = (v, B) => all(v, res(v), B), poss = p => ({ k: 'poss', p });
const S = at(0), P = at(1), Q = at(2);
const head = T => q(1, pr(y, T), r('caput', x, y));
const cases = [
  ['V', [all(0, pr(x, S), all(1, pr(y, P), r('videt', x, y))), pr(c('b'), P)], all(0, pr(x, S), r('videt', x, c('b')))],
  ['V', [r('videt', c('a'), c('b')), pr(c('b'), P)], q(1, pr(y, P), r('videt', c('a'), y))],
  ['V', [q(1, pr(y, P), all(0, pr(x, S), r('videt', x, y)))], all(0, pr(x, S), q(1, pr(y, P), r('videt', x, y)))],
  ['I', [all(0, pr(x, S), q(1, pr(y, P), r('videt', x, y)))], q(1, pr(y, P), all(0, pr(x, S), r('videt', x, y)))],
  ['V', [all(0, pr(x, S), r('amat', x, x))], all(0, pr(x, S), q(1, pr(y, S), r('amat', x, y)))],
  ['I', [q(1, pr(y, S), r('amat', c('a'), y))], r('amat', c('a'), c('a'))],
  ['V', [all(0, pr(x, S), pr(x, P))], every(0, imp(head(S), head(P)))],
  ['I', [all(0, pr(x, S), pr(x, P))], all(0, head(S), head(P))],
  ['V', [all(0, pr(x, S), pr(x, P)), some(0, head(S))], all(0, head(S), head(P))],
  ['V', [], id(c('a'), c('a'))],
  ['V', [id(c('a'), c('b'))], id(c('b'), c('a'))],
  ['V', [id(c('a'), c('b')), id(c('b'), c('d'))], id(c('a'), c('d'))],
  ['V', [id(c('a'), c('b')), r('videt', c('a'), c('d'))], r('videt', c('b'), c('d'))],
  ['I', [pr(c('a'), S), pr(c('b'), S)], id(c('a'), c('b'))],
  ['I', [], q(0, pr(x, S), id(x, x))],
  ['V', [neg(q(0, pr(x, S), pr(x, S)))], q(0, pr(x, S), neg(id(x, x)))],
  ['V', [pr(c('a'), P)], q(0, pr(x, P), id(c('a'), x))],
  ['V', [q(0, pr(x, P), id(c('a'), x))], pr(c('a'), P)],
  ['V', [r('dat', c('a'), c('b'), c('d')), pr(c('b'), P)], q(1, pr(y, P), r('dat', c('a'), y, c('d')))],
  ['V', [iota(0, pr(x, S), pr(x, P))], q(0, pr(x, S), pr(x, P))],
  ['I', [q(0, pr(x, S), pr(x, P))], iota(0, pr(x, S), pr(x, P))],
  ['V', [iota(0, pr(x, S), pr(x, P)), pr(c('a'), S), pr(c('b'), S), pr(c('a'), P), pr(c('b'), P)], id(c('a'), c('b'))],
  ['V', [q(0, pr(x, S), pr(x, P))], { k: 'I', s: S, p: P }],
  ['V', [{ k: 'A', s: S, p: P }], all(0, pr(x, S), pr(x, P))],
  ['V', [poss(q(0, pr(x, S), pr(x, P)))], q(0, pr(x, { k: 'vel', p: S, q: { k: 'poss', p: S } }), poss(pr(x, P)))],
  ['I', [q(0, pr(x, S), poss(pr(x, P)))], poss(q(0, pr(x, S), pr(x, P)))],
  // every man loves some woman, every woman loves some man: no last thing is forced, a finite case exists
  ['I', [all(0, pr(x, S), q(1, pr(y, P), r('amat', x, y))), all(0, pr(x, P), q(1, pr(y, S), r('amat', x, y)))], q(0, pr(x, S), r('amat', x, x))],
  // exactly-one reasoning: a and b are S, a is not b, so "the S" fails
  ['V', [pr(c('a'), S), pr(c('b'), S), neg(id(c('a'), c('b')))], neg(iota(0, pr(x, S), pr(x, S)))],
];
let bad = 0;
cases.forEach((k, i) => {
  const res2 = TC.check(k[0 + 1], k[2]), want = k[0] === 'V' ? 'valid' : 'invalid';
  if (res2.verdict !== want) { bad++; console.log('MISMATCH', i, 'want', want, 'got', res2.verdict, res2.bug ? '(model failed verification)' : ''); }
});
console.log('polyadic cases', cases.length, bad ? 'FAILED ' + bad : 'ok');
process.exit(bad ? 1 : 0);
