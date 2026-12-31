// Reads an argument written in regimented English or Latin and resolves it into the rows of
// the form.  It recognises fixed shapes only and refuses anything else; what it returns is a
// proposed reading for the reader to check, with a note for every choice it made.
//
//   TP.parse(text) -> { ok: true, terms, prem, concl, notes } | { ok: false, errors, notes }
//   a row is { mode, form, s, p, cop, x } with s, p, x indices into terms ("2", or "2!" for non-)
var TP = (function () {
  var MODES = [
    [/^(it is necessary that|necessarily,|necesse est(?: quod| ut)?:?)\s+/i, 'nec'],
    [/^(it is impossible that|impossibile est(?: quod| ut)?:?)\s+/i, 'imp'],
    [/^(it is possible that|possibly,|possibile est(?: quod| ut)?:?)\s+/i, 'poss'],
    [/^(it was the case that|it was once the case that|fuit ita(?: quod| ut)?:?)\s+/i, 'olim'],
    [/^(it will be the case that|erit ita(?: quod| ut)?:?)\s+/i, 'fut'],
    [/^(it is not the case that|it is false that|non est ita(?: quod| ut)?:?|non:)\s+/i, 'neg']
  ];
  var QUANT = [
    [/^(not every|not all|non omnis|non omne|non omnes)\s+/i, 'O'],
    [/^(every|all|each|any|omnis|omne|omnes)\s+/i, 'A'],
    [/^(no|nullus|nulla|nullum|nulli)\s+/i, 'E'],
    [/^(some|a certain|at least one|quidam|quaedam|quoddam|aliquis|aliqua|aliquod|aliquid)\s+/i, 'I'],
    [/^(only|tantum|solus|sola|solum)\s+/i, 'T']
  ];
  // longest first, so that the leftmost match is also the fullest
  var COPULAS = [
    ['is not necessarily|are not necessarily|non necessario est|non necessario sunt', 'nec', true],
    ['necessarily is|necessarily are|is necessarily|are necessarily|must be|necessario est|necessario sunt', 'nec', false],
    ['cannot be|can not be|can\'t be|non possibiliter est|non possibiliter sunt|non potest esse|non possunt esse', 'poss', true],
    ['can be|may be|possibly is|possibly are|is possibly|are possibly|possibiliter est|possibiliter sunt|potest esse|possunt esse', 'poss', false],
    ['will not be|won\'t be|non erit|non erunt', 'erit', true],
    ['will be|erit|erunt', 'erit', false],
    ['was not|were not|wasn\'t|weren\'t|non fuit|non fuerunt', 'fuit', true],
    ['was|were|fuit|fuerunt', 'fuit', false],
    ['is not|are not|isn\'t|aren\'t|non est|non sunt', 'est', true],
    ['is|are|est|sunt', 'est', false]
  ];
  var COP_RE = new RegExp('(?:^|\\s)(' + COPULAS.map(function (c) { return c[0]; }).join('|') + ')(?=\\s|$)', 'i');
  function copulaOf(word) {
    word = word.toLowerCase();
    for (var i = 0; i < COPULAS.length; i++) if (COPULAS[i][0].split('|').indexOf(word) >= 0) return { cop: COPULAS[i][1], neg: COPULAS[i][2] };
    return null;
  }
  var ERGO = /^(therefore|hence|thus|so|consequently|it follows that|ergo|igitur|itaque)[,:]?\s+/i;
  var EXCEPT = /\s+(?:except|but|other than|praeter)\s+/i;
  var REDUP = /,?\s+(?:in so far as|insofar as|inasmuch as|qua|inquantum|in quantum)\s+(?:it is\s+|they are\s+|est\s+)?/i;
  var IRREGULAR = { men: 'man', women: 'woman', people: 'person', children: 'child', homines: 'homo', animalia: 'animal' };

  function clean(t) { return t.replace(/\s+/g, ' ').replace(/^[\s,;:]+|[\s,;:]+$/g, ''); }
  function splitSentences(text) {
    return text.split(/[.;!?\n]+/).map(clean).filter(function (s) { return s.length > 0; });
  }
  // An AI assistant's reply, in the layout the page's prompt asks for: the lines under ARGUMENT
  // are the propositions and the lines under NOTES are its remarks.  List markers, emphasis
  // and code fences are dropped.  Text with no ARGUMENT heading is taken as it stands.
  function unwrap(text) {
    var lines = text.replace(/```[a-z]*/gi, '').replace(/\*\*|__/g, '').split('\n'), arg = [], remarks = [], where = null, found = false;
    lines.forEach(function (line) {
      var l = line.trim();
      if (/^#*\s*ARGUMENT\s*:?$/i.test(l)) { where = 'arg'; found = true; return; }
      if (/^#*\s*NOTES\s*:?$/i.test(l)) { where = 'notes'; return; }
      if (where === 'arg') arg.push(l); else if (where === 'notes' && l) remarks.push(l.replace(/^[-*•]\s+/, ''));
    });
    if (!found) { arg = lines; remarks = []; }
    return { text: arg.map(function (l) { return l.replace(/^\s*(?:\d+[.)]|[-*•])\s+/, ''); }).join('\n'), remarks: remarks };
  }
  // English plurals after a plural copula: "animals" is the term "animal"
  function singular(name) {
    if (IRREGULAR[name]) return IRREGULAR[name];
    if (!/^[a-z' -]+$/.test(name)) return name;
    if (/ies$/.test(name)) return name.replace(/ies$/, 'y');
    if (/(ch|sh|x|ss)es$/.test(name)) return name.replace(/es$/, '');
    if (/s$/.test(name) && !/(ss|us|is)$/.test(name)) return name.replace(/s$/, '');
    return name;
  }
  function termOf(raw, plural) {
    var t = clean(raw).replace(/,$/, ''), neg = false;
    t = t.replace(/^(a|an|the)\s+/i, '');
    var m = /^non[- ]\s*(.+)$/i.exec(t);
    if (m) { neg = true; t = m[1].replace(/^(a|an|the)\s+/i, ''); }
    var name = clean(t).toLowerCase(), shown = /^(this|that|hic|haec|hoc|iste|ista|istud)\s/i.test(clean(t)) ? name : clean(t);
    return { shown: shown, name: plural ? singular(name) : name, neg: neg };
  }
  function parseSentence(raw, notes) {
    var s = raw, mode = 'none', i, m;
    for (i = 0; i < MODES.length; i++) if ((m = MODES[i][0].exec(s))) { mode = MODES[i][1]; s = s.slice(m[0].length); break; }
    var form = null;
    for (i = 0; i < QUANT.length; i++) if ((m = QUANT[i][0].exec(s))) { form = QUANT[i][1]; s = s.slice(m[0].length); break; }
    // a reduplication may contain "it is", so set it aside before looking for the copula
    var third = null, parts, lead = '', rd = REDUP.exec(s);
    if (rd && (form === 'A' || form === null)) { lead = s.slice(0, rd.index); s = s.slice(rd.index + rd[0].length); form = 'R'; }
    var c = COP_RE.exec(s);
    if (!c) return { error: 'I could not find the copula (is, was, will be, can be, necessarily is; est, fuit, erit …).' };
    var copStart = c.index + c[0].length - c[1].length, subj = s.slice(0, copStart), pred = s.slice(copStart + c[1].length), k = copulaOf(c[1]);
    if (form === 'R') { third = subj; subj = lead; }
    if (!clean(subj)) return { error: 'There is no subject before “' + c[1] + '”.' };
    if (!clean(pred)) return { error: 'There is no predicate after “' + c[1] + '”.' };
    if (form === 'A' && EXCEPT.test(subj)) { parts = subj.split(EXCEPT); subj = parts[0]; third = parts[1]; form = 'X'; }
    if (form === 'R' && !clean(third)) return { error: 'After “in so far as” I expected a term, then the copula.' };
    if (form === 'T' || form === 'X' || form === 'R') {
      if (k.cop !== 'est' || k.neg) return { error: 'An exclusive, exceptive or reduplicative proposition must be affirmative and in the present tense here.' };
    } else if (form === null) {
      // no sign of quantity: singular ("Socrates is a man"), unless the wording is plainly indefinite
      if (/^(a|an)\s/i.test(clean(subj)) || /^(are|were|aren't|weren't|sunt|fuerunt|erunt)\b/i.test(c[1]) || /\s(are|sunt)$/i.test(c[1])) {
        form = k.neg ? 'O' : 'I';
        notes.push('“' + raw + '” has no sign of quantity. I read it as indefinite, that is, as particular: “some …”.');
      } else {
        form = k.neg ? 'N' : 'S';
        notes.push('“' + raw + '” has no sign of quantity. I read its subject as a singular term, standing for one thing. If you meant it indefinitely, write “Some …”.');
      }
    } else if (k.neg) {
      if (form === 'I') form = 'O';
      else if (form === 'A') return { error: '“Every … is not …” is ambiguous. Write “No … is …” or “Not every … is …”.' };
      else if (form === 'E') return { error: '“No … is not …” is a double negation. Write “Every … is …”.' };
      else if (form === 'O') return { error: '“Not every … is not …” is a double negation. Write “Some … is …”.' };
    }
    var plural = /^(are|were|aren't|weren't)$/i.test(c[1].split(' ')[0]) || /\sare$/i.test(c[1]);
    return { mode: mode, form: form, cop: k.cop, s: termOf(subj, plural), p: termOf(pred, plural), x: third === null ? null : termOf(third, plural) };
  }
  function parse(text) {
    var notes = [], errors = [], un = unwrap(text || ''), supplied = [];
    var sentences = splitSentences(un.text).map(function (s) {
      var m = /^\(?\[?supplied\]?\)?[:,]?\s+/i.exec(s);
      if (m) { s = s.slice(m[0].length); supplied.push(s); }
      return s;
    });
    supplied.forEach(function (s) { notes.push('Supplied, not stated in the original: “' + s + '”. Decide whether you grant it; remove it from the form if not.'); });
    if (sentences.length < 2) return { ok: false, notes: notes, errors: [{ sentence: '', message: 'Write at least one premise and a conclusion, each as its own sentence.' }] };
    var conclIdx = -1, rows = [];
    sentences.forEach(function (s, i) {
      var m = ERGO.exec(s), body = m ? s.slice(m[0].length) : s;
      if (m) { if (conclIdx >= 0) errors.push({ sentence: s, message: 'There are two conclusions. Mark only one sentence with “therefore” or “ergo”.' }); conclIdx = i; }
      var r = parseSentence(body, notes);
      if (r.error) errors.push({ sentence: s, message: r.error });
      rows.push(r);
    });
    if (conclIdx < 0) { conclIdx = sentences.length - 1; notes.push('No sentence begins with “therefore” or “ergo”, so I took the last sentence as the conclusion.'); }
    if (sentences.length - 1 > 4) errors.push({ sentence: '', message: 'The form takes at most four premises; this has ' + (sentences.length - 1) + '.' });
    if (errors.length) return { ok: false, errors: errors, notes: notes };
    // gather the terms, treating a plural and its singular as one term
    var terms = [];
    function index(t) {
      var name = IRREGULAR[t.name] || t.name, i;
      for (i = 0; i < terms.length; i++) {
        var a = terms[i], same = a === name || a + 's' === name || a + 'es' === name || name + 's' === a || name + 'es' === a
          || (a.replace(/ies$/, 'y') === name) || (name.replace(/ies$/, 'y') === a);
        if (same) {
          if (a !== t.name && notes.indexOf('I took “' + t.name + '” and “' + a + '” to be the same term.') < 0) notes.push('I took “' + t.name + '” and “' + a + '” to be the same term.');
          if (name.length < a.length) terms[i] = name;
          return i;
        }
      }
      terms.push(name); return terms.length - 1;
    }
    var sing = [], shown = {};
    var out = rows.map(function (r) {
      var s = index(r.s), x = r.x ? index(r.x) : 0, p = index(r.p);
      if (r.form === 'S' || r.form === 'N') { sing[s] = true; if (!shown.hasOwnProperty(s)) shown[s] = r.s.shown; }
      return { mode: r.mode, form: r.form, cop: r.cop, s: s + (r.s.neg ? '!' : ''), p: p + (r.p.neg ? '!' : ''), x: x + (r.x && r.x.neg ? '!' : '') };
    });
    if (terms.length > 5) return { ok: false, notes: notes, errors: [{ sentence: '', message: 'The form takes at most five terms; I found ' + terms.length + ': ' + terms.join(', ') + '. If two of these are meant as one term, write them the same way.' }] };
    if (terms.length < 2) terms.push('');
    for (var si in shown) terms[si] = shown[si];          // a name keeps its capital
    sing = terms.map(function (_, i) { return !!sing[i]; });
    var concl = out[conclIdx], prem = out.filter(function (_, i) { return i !== conclIdx; });
    if (conclIdx !== sentences.length - 1) notes.push('The conclusion was not stated last; I moved it to the end.');
    return { ok: true, terms: terms, sing: sing, prem: prem, concl: concl, notes: notes, remarks: un.remarks };
  }
  return { parse: parse };
})();
if (typeof module !== 'undefined') module.exports = TP;
