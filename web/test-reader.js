// Tests for polyadic.js: reads each argument, checks it, and compares the verdict.
// Run with:  node web/test-reader.js
const TPOL = require('./polyadic.js'), TC = require('./checker.js');
let bad = 0;
function t(want, text, verbs, show) {
  const r = TPOL.parse(text, verbs || '');
  if (!r.ok) { if (want !== 'E') { bad++; console.log('FAIL (not read): ' + text + '\n   ' + r.errors.map(e => e.message).join(' / ')); } return; }
  if (want === 'E') { bad++; console.log('FAIL (expected an error): ' + text); return; }
  const v = TC.check(r.prem.map(p => p.ast), r.concl.ast).verdict, got = v === 'valid' ? 'V' : v === 'invalid' ? 'I' : '?';
  const shown = TPOL.show(r.concl.ast, r);
  if (got !== want || (show && shown !== show)) { bad++; console.log('FAIL: ' + text + '\n   want ' + want + ' got ' + got + '   ' + r.prem.map(p => TPOL.show(p.ast, r)).join(' ; ') + ' ⊢ ' + shown); }
}
t('V', 'Every man sees every donkey. Brunellus is a donkey. Therefore every man sees Brunellus.', '', '(∀x.man x)(sees x Brunellus)');
t('V', 'Socrates sees Brunellus. Brunellus is a donkey. Therefore Socrates sees some donkey.', 'sees', '(∃x.donkey x)(sees Socrates x)');
t('I', 'Every man sees some donkey. Therefore some donkey is a thing that every man sees.', 'sees');
t('V', 'Every man loves himself. Therefore every man loves some man.');
t('I', 'Socrates loves some man. Therefore Socrates loves himself.');
t('I', 'Every horse is an animal. Therefore every head of some horse is a head of some animal.');
t('V', 'Every horse is an animal. Some head of some horse is a head of some horse. Therefore every head of some horse is a head of some animal.');
t('V', 'Cicero is the same as Tully. Cicero is an orator. Therefore Tully is an orator.');
t('V', 'Cicero is the same as Tully. Therefore Tully is the same as Cicero.');
t('I', 'Cicero is an orator. Tully is an orator. Therefore Cicero is the same as Tully.');
t('V', 'Cicero is not the same as Tully. Cicero is an orator. Tully is an orator. Therefore it is not the case that the orator is an orator.');
t('V', 'Every man who sees some donkey is happy. Socrates is a man. Socrates sees Brunellus. Brunellus is a donkey. Therefore Socrates is happy.', 'sees');
t('V', 'No man sees any donkey. Brunellus is a donkey. Socrates is a man. Therefore Socrates does not see Brunellus.', 'sees');
t('V', 'Omnis homo videt omnem asinum. Brunellus est asinus. Ergo omnis homo videt Brunellum.', 'videt');
t('V', 'Omnis homo amat se. Ergo omnis homo amat aliquem hominem.');
t('V', 'Sortes non est idem quod Plato. Sortes est homo. Plato est homo. Ergo non: Sortes est idem quod Plato.');
t('I', 'Every man loves some woman. Every woman loves some man. Therefore some man loves himself.');
t('V', 'The king is bald. Therefore some king is bald.');
t('I', 'Some king is bald. Therefore the king is bald.');
t('E', 'Socrates admires Plato. Therefore Socrates admires Plato.');
console.log(bad ? 'FAILED: ' + bad : 'ok');
process.exit(bad ? 1 : 0);
