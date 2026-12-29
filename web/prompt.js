// Builds the prompt a reader gives to an AI assistant of their own choosing, so that the
// assistant resolves a prose argument into sentences parser.js can read.  Nothing is sent
// anywhere by this page.
var TPROMPT = (function () {
  var RULES = [
    'You are helping a student of scholastic logic resolve an argument into syllogistic form. Your task is interpretation only: do NOT say whether the argument is valid, and do not improve it.',
    '',
    'Rewrite the argument below as a short list of propositions, each on its own line, using ONLY these sentence shapes:',
    '',
    '  Every S is P.        No S is P.        Some S is P.        Some S is not P.        Not every S is P.',
    '  Only S is P.         Every S except X is P.         Every S, in so far as it is R, is P.',
    '',
    'The copula may also be: was, will be, can be, necessarily is (and: was not, will not be, cannot be, is not necessarily).',
    'A whole sentence may be prefixed by: "It is necessary that", "It is possible that", "It is impossible that", "It was the case that", "It will be the case that", "It is not the case that".',
    '',
    'Rules:',
    '1. S, P, X and R are terms: nouns or noun phrases, singular, lower case. Use the author\'s own words for them wherever you can.',
    '2. The same term must be written the same way, word for word, every time it occurs. Use at most five different terms.',
    '   To negate a term, write "non-" before exactly that term: if one line has "thing that comes by nature", the negation is "non-thing that comes by nature", never a new phrase such as "unnatural thing".',
    '   A term that appears only once cannot connect anything; check that every term occurs at least twice.',
    '3. No verb other than the copula. Recast other verbs: "men love wisdom" becomes "Every man is a lover of wisdom."',
    '4. A statement about an individual keeps its name and takes no quantifier: "Socrates is a man."',
    '5. At most four premises, then the conclusion on the last line, beginning with "Therefore".',
    '6. If the argument relies on a premise the author did not state, include it and begin that line with "(supplied)". Supply only what the argument needs.',
    '7. If the text has "can", "must", "necessarily" or "possibly", decide whether it governs the whole proposition (use a prefix) or only the predicate (use the copula), and say which you chose and why.',
    '8. If the argument is in Latin you may use: Omnis / Nullus / Quidam / Non omnis S est P; Quidam S non est P; Tantum S est P; est, fuit, erit, possibiliter est, necessario est; Ergo.',
    '',
    'Reply in exactly this layout, with nothing before it:',
    '',
    'ARGUMENT',
    '<one proposition per line; the last begins with "Therefore">',
    '',
    'NOTES',
    '- <each premise you supplied, and why the argument needs it>',
    '- <each place where the text could be read another way, with the alternative reading>',
    '- <anything in the text you left out, and why>',
    '',
    'The argument:',
    ''
  ].join('\n');
  function build(prose) { return RULES + '"""\n' + String(prose).trim() + '\n"""\n'; }
  return { build: build };
})();
if (typeof module !== 'undefined') module.exports = TPROMPT;
