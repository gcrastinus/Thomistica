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
  if (got !== want || (show && shown !== show && TPOL.show(r.prem[0].ast, r) !== show)) { bad++; console.log('FAIL: ' + text + '\n   want ' + want + ' got ' + got + '   ' + r.prem.map(p => TPOL.show(p.ast, r)).join(' ; ') + ' ⊢ ' + shown); }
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
// three-place verbs
t('V', 'Socrates gives Brunellus to Plato. Brunellus is a donkey. Therefore Socrates gives some donkey to Plato.', 'gives to', '(∃x.donkey x)(gives Socrates x Plato)');
t('V', 'Every man gives some donkey to every woman. Xanthippe is a woman. Socrates is a man. Therefore Socrates gives some donkey to Xanthippe.', 'gives');
t('I', 'Socrates gives some donkey to Plato. Therefore Plato gives some donkey to Socrates.', 'gives to');
t('V', 'Plato takes Brunellus from Socrates. Socrates is a man. Therefore Plato takes Brunellus from some man.', 'takes from');
// tensed and modal copulas
t('V', 'It was the case that Socrates is white. Therefore Socrates was white.', '', 'P(white) Socrates');
t('I', 'Some man was white. Therefore it is possible that some man is white.');
t('V', 'It was the case that some man is white. Therefore some man was white.');
t('I', 'Some man was white. Therefore some man is white.');
t('V', 'Every man will be dead. Socrates is a man. Therefore Socrates will be dead.');
t('I', 'Socrates can be white. Therefore Socrates is white.');
t('V', 'Socrates is white. Therefore Socrates can be white.');
t('V', 'Socrates necessarily is a man. Therefore Socrates is a man.');
t('V', 'Socrates was not white. Therefore it is not the case that Socrates was white.');
t('V', 'Sortes fuit albus. Sortes est idem quod Plato. Ergo Plato fuit albus.');
t('V', 'Socrates cannot be a stone. Therefore Socrates is not a stone.');
// tensed and modal verbs, by auxiliary
t('V', 'Socrates sees Brunellus. Therefore Socrates can see Brunellus.', 'sees');
t('I', 'Socrates will see some donkey. Therefore Socrates sees some donkey.', 'sees');
t('V', 'Socrates was the same as Tully. Therefore it was the case that Tully is the same as Socrates.');
// past-tense verbs
t('V', 'It was the case that Socrates sees Brunellus. Therefore Socrates saw Brunellus.', 'sees', 'P(sees Socrates Brunellus)');
t('I', 'Socrates saw Brunellus. Therefore Socrates sees Brunellus.', 'sees');
t('V', 'Socrates loved Xanthippe. Xanthippe is the same as Plato. Therefore Socrates loved Plato.', 'loves');
t('V', 'Socrates did not see Brunellus. Therefore it is not the case that Socrates saw Brunellus.', 'sees');
t('V', 'Socrates gave Brunellus to Plato. Therefore it was the case that Socrates gives Brunellus to Plato.', 'gives to');
t('I', 'Some man taught Plato. Therefore it was the case that some man teaches Plato.', 'teaches');
t('V', 'It was the case that some man teaches Plato. Therefore some man taught Plato.', 'teaches');
t('V', 'Sortes amavit Platonem. Ergo fuit ita: Sortes amat Platonem.', 'amat');
t('V', 'Socrates smote Plato. Therefore it was the case that Socrates smites Plato.', 'smites/smote/smitten');
// passives
t('V', 'Socrates sees Brunellus. Therefore Brunellus is seen by Socrates.', 'sees', 'sees Socrates Brunellus');
t('V', 'Brunellus is seen by Socrates. Therefore Socrates sees Brunellus.', 'sees');
t('V', 'Every donkey is seen by some man. Brunellus is a donkey. Therefore Brunellus is seen by some man.', 'sees');
t('I', 'Every donkey is seen by some man. Therefore some man sees every donkey.', 'sees');
t('V', 'Some man sees every donkey. Therefore every donkey is seen by some man.', 'sees');
t('V', 'Socrates sees Brunellus. Therefore Brunellus is seen.', 'sees');
t('V', 'Brunellus is not seen. Therefore Socrates does not see Brunellus.', 'sees');
t('V', 'Brunellus was seen by Socrates. Therefore Socrates saw Brunellus.', 'sees');
t('V', 'Socrates gives Brunellus to Plato. Therefore Brunellus is given to Plato by Socrates.', 'gives to');
t('V', 'Brunellus is given by Socrates to Plato. Therefore Socrates gives Brunellus to Plato.', 'gives to');
t('V', 'Brunellus can be seen by Socrates. Therefore Socrates can see Brunellus.', 'sees');
t('V', 'Sortes videt Brunellum. Ergo Brunellus videtur a Sorte.', 'videt');
t('V', 'Plato amatur a Sorte. Ergo Sortes amat Platonem.', 'amat');
// being
t('V', 'Socrates subsists. Therefore Socrates is a real being.');
t('I', 'Socrates exists. Therefore Socrates is a real being.');
t('V', 'Socrates sees some donkey that subsists. Therefore some donkey exists.', 'sees');
t('I', 'Socrates sees Brunellus. Therefore Brunellus exists.', 'sees');
t('V', 'Sortes est idem quod Plato. Sortes est ens reale. Ergo Plato est.');
t('E', 'Socrates admires Plato. Therefore Socrates admires Plato.');
console.log(bad ? 'FAILED: ' + bad : 'ok');
process.exit(bad ? 1 : 0);
