// Compares checker.js with Lean on random arguments.  Run from the repository root, after
// `lake build`:   node web/crosscheck.js [count] [seed] [forms]
// With a third argument the terms include abstract terms and being in its three senses.
//
// Each argument the checker calls invalid must be rejected by the tactic `scholastice`; one the
// tactic proves would be a disagreement.  Arguments the checker calls valid are expected to be
// proved, though the tactic is not complete, so a failure there is reported but is not an error.
const TC = require('./checker.js');
const fs = require('fs'), os = require('os'), path = require('path'), { spawnSync } = require('child_process');
const count = parseInt(process.argv[2] || '200', 10);
let seed = parseInt(process.argv[3] || '1', 10);
const FORMS = !!process.argv[4];
function rnd(n) { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed % n; }

function term(d) {
  if (FORMS && rnd(3) === 0) {
    const j = rnd(d <= 0 ? 2 : 3);
    if (j === 0) return { k: 'abs', a: rnd(3) };
    if (j === 1) return { k: 'ens', s: ['primarius', 'realis', 'rationis'][rnd(3)] };
    return { k: 'absDe', a: rnd(3), s: term(d - 1) };
  }
  const k = d <= 0 ? 0 : rnd(10);
  if (k < 4) return { k: 'atom', a: rnd(3) };
  if (k === 4) return { k: 'non', p: term(d - 1) };
  if (k === 5) return { k: 'aliud', p: term(d - 1) };
  if (k === 6) return { k: ['et', 'vel'][rnd(2)], p: term(d - 1), q: term(d - 1) };
  return { k: ['olim', 'fut', 'poss'][k - 7], p: term(d - 1) };
}
function prop(d) {
  const k = d <= 0 ? 0 : rnd(10);
  if (k < 5) return { k: 'AEIO'[rnd(4)], s: term(2), p: term(2) };
  if (k === 5) return { k: 'neg', p: prop(d - 1) };
  if (k === 6) return { k: ['et', 'vel', 'si'][rnd(3)], p: prop(d - 1), q: prop(d - 1) };
  return { k: ['poss', 'olim', 'fut'][k - 7], p: prop(d - 1) };
}
const names = ['ta', 'tb', 'tc'];
const TN = { non: 'Trm.non', aliud: 'Trm.aliud', et: 'Trm.et', vel: 'Trm.vel', olim: 'Trm.olim', fut: 'Trm.futurum', poss: 'Trm.possibile' };
const PN = { neg: 'Prp.neg', et: 'Prp.et', vel: 'Prp.vel', si: 'Prp.si', olim: 'Prp.olim', fut: 'Prp.futurum', poss: 'Prp.possibile' };
function lt(f) {
  if (f.k === 'abs') return '(Trm.abs .' + names[f.a] + ')';
  if (f.k === 'absDe') return '(Trm.absDe .' + names[f.a] + ' ' + lt(f.s) + ')';
  if (f.k === 'ens') return '(Trm.ens .' + f.s + ')';
  return lt0(f);
}
function lt0(f) { return f.k === 'atom' ? names[f.a] : '(' + TN[f.k] + ' ' + lt(f.p) + (f.q ? ' ' + lt(f.q) : '') + ')'; }
function lp(f) {
  if ('AEIO'.includes(f.k)) return '(Prp.' + f.k + ' ' + lt(f.s) + ' ' + lt(f.p) + ')';
  return '(' + PN[f.k] + ' ' + lp(f.p) + (f.q ? ' ' + lp(f.q) : '') + ')';
}

const cases = [];
for (let i = 0; i < count; i++) {
  const prem = Array.from({ length: 1 + rnd(2) }, () => prop(2)), concl = prop(2);
  // every third argument declares one or two of the terms singular
  const sing = i % 3 === 2 ? (rnd(2) ? [rnd(3)] : [0, 1 + rnd(2)]) : [];
  // with abstract terms and being, half the arguments also assume a term essential or simple
  const ess = FORMS && rnd(2) ? [rnd(3)] : [], simp = FORMS && rnd(4) === 0 ? [rnd(3)] : [];
  const verdict = TC.check(prem, concl, { singular: sing, essential: ess, simple: simp }).verdict, claim = '[' + prem.map(lp).join(', ') + ']';
  const hyps = sing.map((a, j) => '(h' + j + ' : M.Singularis ' + names[a] + ')')
    .concat(ess.map((a, j) => '(e' + j + ' : M.Essentialis .' + names[a] + ')'), simp.map((a, j) => '(s' + j + ' : M.TerminusSimplex .' + names[a] + ')'));
  const steps = ess.map((_, j) => 'have e' + j + "' := e" + j + '.consequens; ').join('') + simp.map((_, j) => 'have s' + j + "' := s" + j + '.consequens; ').join('')
    + (sing.length ? 'unfold Model.Singularis at ' + sing.map((_, j) => 'h' + j).join(' ') + '; ' : '');
  const lean = hyps.length === 0 ? 'example : ' + claim + ' ⊨ ' + lp(concl) + ' := by scholastice'
    : 'example (M : Model Res) ' + hyps.join(' ') + ' : M.Sequitur ' + claim + ' ' + lp(concl) + ' := by ' + steps + 'scholastice';
  cases.push({ verdict: verdict, lean: lean, sing: sing.length > 0 });
}
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'thomistica-'));
const tally = {}; let disagreements = 0;
for (let k = 0; k < cases.length; k += 40) {          // Lean stops reporting after 100 errors
  const chunk = cases.slice(k, k + 40), file = path.join(dir, 'Cross' + k + '.lean');
  fs.writeFileSync(file, 'import Thomistica\nopen Thomistica\nvocabulum Res := ta, tb, tc\n' + chunk.map(c => c.lean).join('\n') + '\n');
  const out = spawnSync('lake', ['env', 'lean', file], { encoding: 'utf8' });
  const failed = new Set([...(out.stdout + out.stderr).matchAll(/\.lean:(\d+):\d+: error/g)].map(m => parseInt(m[1], 10)));
  if (/unknown (module|package)|failed to|object file .* does not exist|build failed/i.test(out.stdout + out.stderr) || out.status === null) { console.log('Lean did not run: ' + (out.stdout + out.stderr).slice(0, 300)); process.exit(2); }
  chunk.forEach((c, j) => {
    const proved = !failed.has(j + 4), key = (c.sing ? 'singular: ' : '') + c.verdict + (proved ? ', Lean proves' : ', Lean rejects');
    tally[key] = (tally[key] || 0) + 1;
    if (c.verdict === 'invalid' && proved) { disagreements++; console.log('DISAGREEMENT: ' + c.lean); }
    if (c.verdict === 'valid' && !proved) console.log('valid, but the tactic did not find the proof: ' + c.lean);
  });
}
console.log(tally);
if (disagreements) { console.log('FAILED'); process.exit(1); } else console.log('ok: no disagreement');
