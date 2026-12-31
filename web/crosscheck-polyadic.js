// Compares the polyadic part of checker.js with Lean on random arguments.  Run from the
// repository root, after `lake build`:   node web/crosscheck-polyadic.js [count] [seed]
//
// An argument the checker calls invalid must be rejected by the tactic `polyadice`; one the
// tactic proves would be a disagreement.  The tactic is not complete, so an argument the checker
// calls valid and the tactic does not prove is reported but is not an error.
const TC = require('./checker.js');
const fs = require('fs'), os = require('os'), path = require('path'), { spawnSync } = require('child_process');
const count = parseInt(process.argv[2] || '200', 10);
let seed = parseInt(process.argv[3] || '1', 10);
function rnd(n) { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return (seed >> 8) % n; }

const consts = ['ca', 'cb'];
function sterm() { return rnd(3) === 0 ? { c: consts[rnd(2)] } : { v: rnd(2) }; }
function term() { const k = rnd(8); return k < 6 ? { k: 'atom', a: rnd(2) } : k === 6 ? { k: 'non', p: { k: 'atom', a: rnd(2) } } : { k: 'poss', p: { k: 'atom', a: rnd(2) } }; }
function atomic() {
  const k = rnd(10);
  if (k < 4) return { k: 'pr', t: sterm(), P: term() };
  if (k < 7) return { k: 'r', R: 'rr', args: [sterm(), sterm()] };
  if (k < 9) return { k: 'id', a: sterm(), b: sterm() };
  return { k: 'ex1', a: sterm() };
}
function frm(d) {
  const k = d <= 0 ? 0 : rnd(12);
  if (k < 3) return atomic();
  if (k === 3) return { k: 'neg', p: frm(d - 1) };
  if (k === 4) return { k: 'et', p: frm(d - 1), q: frm(d - 1) };
  if (k === 5) return { k: 'poss', p: frm(d - 1) };
  if (k === 6) return { k: 'iota', x: rnd(2), A: frm(d - 1), B: frm(d - 1) };
  if (k < 10) return { k: 'q', x: rnd(2), A: frm(d - 1), B: frm(d - 1) };
  return { k: 'neg', p: { k: 'q', x: rnd(2), A: frm(d - 1), B: { k: 'neg', p: frm(d - 1) } } };
}
// a conclusion related to a premise, so that valid arguments turn up
function variant(f) {
  const k = rnd(5);
  if (f.k === 'q' && k === 0) return { k: 'q', x: f.x, A: f.B, B: f.A };
  if (f.k === 'q' && k === 1) return { k: 'q', x: f.x, A: f.A, B: f.A };
  if (f.k === 'iota') return { k: 'q', x: f.x, A: f.A, B: f.B };
  if (f.k === 'et') return rnd(2) ? f.p : f.q;
  if (k === 2) return { k: 'poss', p: f };
  if (k === 3) return { k: 'neg', p: { k: 'neg', p: f } };
  return frm(2);
}
const tn = ['ta', 'tb'];
function lt(f) { return f.k === 'atom' ? tn[f.a] : f.k === 'non' ? '(Trm.non ' + lt(f.p) + ')' : '(Trm.possibile ' + lt(f.p) + ')'; }
function ls(t) { return t.hasOwnProperty('c') ? '(.par .' + t.c + ')' : '(.var ' + t.v + ')'; }
function lf(f) {
  switch (f.k) {
    case 'pr': return '(.praed ' + ls(f.t) + ' ' + lt(f.P) + ')';
    case 'r': return '(.duo .rr ' + f.args.map(ls).join(' ') + ')';
    case 'id': return '(.idem ' + ls(f.a) + ' ' + ls(f.b) + ')';
    case 'ex1': return '(.exsistit ' + ls(f.a) + ')';
    case 'neg': return '(.neg ' + lf(f.p) + ')';
    case 'et': return '(.et ' + lf(f.p) + ' ' + lf(f.q) + ')';
    case 'poss': return '(.possibile ' + lf(f.p) + ')';
    case 'q': return '(.aliquis ' + f.x + ' ' + lf(f.A) + ' ' + lf(f.B) + ')';
    case 'iota': return '(.unicus ' + f.x + ' ' + lf(f.A) + ' ' + lf(f.B) + ')';
  }
  throw new Error(f.k);
}
const head = 'import Thomistica\nopen Thomistica\nvocabulum Res := ta, tb\ninductive V | rr\ninductive N | ca | cb\n';
const cases = [];
for (let i = 0; i < count; i++) {
  const prem = Array.from({ length: 1 + rnd(2) }, () => frm(2)), concl = rnd(2) ? variant(prem[0]) : frm(2);
  cases.push({ verdict: TC.check(prem, concl, { maxSteps: 150000 }).verdict,
    lean: 'example : ([' + prem.map(lf).join(', ') + '] : List (Frm Res V N)) ⊨ₚ ' + lf(concl) + ' := by polyadice' });
}
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'thomistica-'));
const tally = {}; let disagreements = 0;
for (let k = 0; k < cases.length; k += 40) {          // Lean stops reporting after 100 errors
  const chunk = cases.slice(k, k + 40), file = path.join(dir, 'CrossP' + k + '.lean');
  fs.writeFileSync(file, head + chunk.map(c => c.lean).join('\n') + '\n');
  const out = spawnSync('lake', ['env', 'lean', file], { encoding: 'utf8' });
  const failed = new Set([...(out.stdout + out.stderr).matchAll(/\.lean:(\d+):\d+: error/g)].map(m => parseInt(m[1], 10)));
  if (/unknown (module|package)|failed to|object file .* does not exist|build failed/i.test(out.stdout + out.stderr) || out.status === null) { console.log('Lean did not run: ' + (out.stdout + out.stderr).slice(0, 300)); process.exit(2); }
  chunk.forEach((c, j) => {
    const proved = !failed.has(j + 6), key = c.verdict + (proved ? ', Lean proves' : ', Lean rejects');
    tally[key] = (tally[key] || 0) + 1;
    if (c.verdict === 'invalid' && proved) { disagreements++; console.log('DISAGREEMENT: ' + c.lean); }
    if (c.verdict === 'valid' && !proved) console.log('valid, but the tactic did not find the proof: ' + c.lean);
  });
}
console.log(tally);
if (disagreements) { console.log('FAILED'); process.exit(1); } else console.log('ok: no disagreement');
