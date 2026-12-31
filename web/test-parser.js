// Tests for parser.js.  Run with:  node web/test-parser.js
const TP = require('./parser.js');
let bad = 0;
function row(r, terms) { const t = v => (v.endsWith('!') ? 'non-' : '') + terms[parseInt(v)]; return [r.mode, r.form, t(r.s), r.cop, t(r.p)].concat(r.form === 'X' || r.form === 'R' ? [t(r.x)] : []).join(' '); }
function ok(text, want) {
  const r = TP.parse(text);
  const got = r.ok ? r.prem.concat([r.concl]).map(x => row(x, r.terms)).join(' | ') : 'ERROR: ' + r.errors.map(e => e.message).join(' / ');
  if (got !== want) { bad++; console.log('FAIL\n  ' + text + '\n  got  ' + got + '\n  want ' + want); }
}
function err(text, part) {
  const r = TP.parse(text);
  if (r.ok || !r.errors.some(e => e.message.includes(part))) { bad++; console.log('FAIL (expected an error with "' + part + '")\n  ' + text + '\n  ' + JSON.stringify(r.ok ? 'parsed' : r.errors)); }
}
ok('Every man is an animal. No animal is a stone. Therefore no man is a stone.',
   'none A man est animal | none E animal est stone | none E man est stone');
ok('All men are animals. Some animals are not men.',
   'none A man est animal | none O animal est man');
ok('Omnis homo est animal. Nullum animal est lapis. Ergo nullus homo est lapis.',
   'none A homo est animal | none E animal est lapis | none E homo est lapis');
ok('Tantum homo est risibilis; ergo omne risibile est homo',
   'none T homo est risibilis | none A risibile est homo');
ok('Only man is risible. Therefore every risible is a man.',
   'none T man est risible | none A risible est man');
ok('Some sitting thing can be standing. Therefore it is possible that some sitting thing is standing.',
   'none I sitting thing poss standing | poss I sitting thing est standing');
ok('It was the case that some man is white. Therefore some man was white.',
   'olim I man est white | none I man fuit white');
ok('Every animal except man is irrational. Therefore no man is irrational.',
   'none X animal est irrational man | none E man est irrational');
ok('Every man, in so far as it is rational, is risible. Ergo every man is risible.',
   'none R man est risible rational | none A man est risible');
ok('Socrates is a man. Every man is mortal. Therefore Socrates is mortal.',
   'none S Socrates est man | none A man est mortal | none S Socrates est mortal');
ok('Not every man is white. Therefore some man is not white.',
   'none O man est white | none O man est white');
ok('No chimaera is an animal. So every chimaera is a non-animal.',
   'none E chimaera est animal | none A chimaera est non-animal');
ok('Every man necessarily is an animal. Therefore every man can be an animal.',
   'none A man nec animal | none A man poss animal');
ok('Therefore some man will be white. Every man will be white.',
   'none A man erit white | none I man erit white');
ok('Necesse est: omnis homo est animal. Ergo omnis homo est animal.',
   'nec A homo est animal | none A homo est animal');
ok('Quidam homo non est albus. Ergo non omnis homo est albus.',
   'none O homo est albus | none O homo est albus');
ok('Some man cannot be a stone. Therefore some man is not a stone.',
   'none O man poss stone | none O man est stone');
err('Every man is not a stone. Therefore no man is a stone.', 'ambiguous');
err('Men love wisdom. Therefore some men love wisdom.', 'copula');
err('Every man is an animal.', 'at least one premise');
err('Only man was risible. Therefore some man is risible.', 'present tense');
err('Every a is b. Every c is d. Every e is f. Therefore every a is f.', 'at most five terms');
const reply = 'Here is the regimentation.\n\n**ARGUMENT**\n1. Every virtue is a habit.\n2. (supplied) Every habit is a quality.\n3. Therefore every virtue is a quality.\n\nNOTES\n- I supplied the premise that every habit is a quality.\n- "Virtue" is taken generally.\n';
ok(reply, 'none A virtue est habit | none A habit est quality | none A virtue est quality');
const rr = TP.parse(reply);
if (!rr.ok || rr.remarks.length !== 2 || !rr.notes.some(x => x.includes('Supplied'))) { bad++; console.log('FAIL reply', rr); }
ok('```\nARGUMENT:\n- Omnis virtus est habitus.\n- Ergo quidam habitus est virtus.\n```', 'none A virtus est habitus | none I habitus est virtus');
ok('Socrates is not a stone. Therefore some man is not a stone.', 'none N Socrates est stone | none O man est stone');
ok('A man is running. Therefore some man is running.', 'none I man est running | none I man est running');
ok('Men are animals. Therefore some man is an animal.', 'none I man est animal | none I man est animal');
ok('Sortes est albus. Sortes est homo. Ergo quidam homo est albus.', 'none S Sortes est albus | none S Sortes est homo | none I homo est albus');
ok('This man was white. Therefore some man was white.', 'none S this man fuit white | none I man fuit white');
const sgl = TP.parse('Socrates is a man. Every man is mortal. Therefore Socrates is mortal.');
if (!sgl.ok || sgl.sing.join() !== 'true,false,false') { bad++; console.log('FAIL sing', sgl.sing); }
const n = TP.parse('Socrates is a man. Every man is mortal. Socrates is mortal.');
if (!n.ok || n.notes.length < 2) { bad++; console.log('FAIL notes', n.notes); }
// abstract terms and being: "1^0" is the abstract form of term 1 in term 0, "E3" being in the widest sense
function raw(text, want, declared) {
  const r = TP.parse(text, declared);
  const got = r.ok ? r.terms.join(',') + ' / ' + r.abs.join(',') + ' / ' + r.prem.concat([r.concl]).map(x => x.form + ' ' + x.s + ' ' + x.cop + ' ' + x.p).join(' | ') : 'ERROR: ' + r.errors.map(e => e.message).join(' / ');
  if (got !== want) { bad++; console.log('FAIL\n  ' + text + '\n  got  ' + got + '\n  want ' + want); }
}
raw('Socrates is white. Therefore the whiteness of Socrates exists.', 'Socrates,white / ,whiteness / S 0 est 1 | S 1^0 est E3');
raw("Socrates's whiteness is a real being. Therefore Socrates is white.", 'Socrates,white / ,whiteness / S 1^0 est E2 | S 0 est 1');
raw('Socrates is a man. Therefore some man is a humanity.', 'Socrates,man / ,humanity / S 0 est 1 | I 1 est 1^');
raw('Sortes est albus. Ergo albedo Sortis est.', 'Sortes,albus / ,albedo / S 0 est 1 | S 1^0 est E3');
raw('Every whiteness is a real being. Some whiteness does not subsist. Therefore some white thing exists.', 'white thing, / whiteness, / A 0^ est E2 | O 0^ est E1 | I 0 est E3');
raw('Plato is brave. Therefore the courage of Plato exists.', 'Plato,brave / ,courage / S 0 est 1 | S 1^0 est E3', 'courage = brave');
raw('Every wise thing is good. The wisdom of Socrates exists. Therefore Socrates is good.', 'wise thing,good,Socrates / wisdom,, / A 0 est 1 | S 0^2 est E3 | S 2 est 1');
raw('Humanity is not a real being. Therefore no man existed.', 'man, / humanity, / O 0^ est E2 | E 0 fuit E3');
raw('Every witness is honest. Therefore some witness is honest.', 'witness,honest / , / A 0 est 1 | I 0 est 1');
console.log(bad ? 'FAILED: ' + bad : 'ok');
process.exit(bad ? 1 : 0);
