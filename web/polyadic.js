// Reads sentences with verbs, names, relative clauses and identity into the polyadic formulae
// of checker.js (Polyadica.lean, after Klima's AMPL), and prints those formulae in Klima's
// notation and as Lean.  Like parser.js it recognises fixed shapes only and reports each choice.
//
//   TPOL.parse(text, verbs) -> { ok: true, terms, names, verbs, prem: [{ ast, text }], concl, notes }
//                            | { ok: false, errors, notes }
//   TPOL.show(ast, voc) -> "(∀x.homo x)(∃y.asinus y)(videt x y)"      TPOL.lean(result) -> Lean text
var TPOL = (function () {
  var ERGO = /^(therefore|hence|thus|so|consequently|it follows that|ergo|igitur|itaque)[,:]?\s+/i;
  var MODES = [
    [/^(it is necessary that|necesse est(?: quod| ut)?:?)\s+/i, 'nec'], [/^(it is impossible that|impossibile est(?: quod| ut)?:?)\s+/i, 'imp'],
    [/^(it is possible that|possibile est(?: quod| ut)?:?)\s+/i, 'poss'], [/^(it was the case that|fuit ita(?: quod| ut)?:?)\s+/i, 'olim'],
    [/^(it will be the case that|erit ita(?: quod| ut)?:?)\s+/i, 'fut'], [/^(it is not the case that|non est ita(?: quod| ut)?:?|non:)\s+/i, 'neg']];
  var DET = { every: 'all', each: 'all', all: 'all', any: 'any', omnis: 'all', omne: 'all', omnem: 'all', omnes: 'all', quemlibet: 'all', quamlibet: 'all',
    some: 'some', a: 'some', an: 'some', quidam: 'some', quaedam: 'some', quoddam: 'some', quendam: 'some', quandam: 'some', aliquis: 'some', aliqua: 'some',
    aliquem: 'some', aliquam: 'some', aliquod: 'some', no: 'no', nullus: 'no', nulla: 'no', nullum: 'no', nullam: 'no', the: 'the' };
  var REFL = { itself: 1, himself: 1, herself: 1, themselves: 1, se: 1, seipsum: 1, seipsam: 1 };
  var RELPRON = { who: 1, that: 1, which: 1, qui: 1, quae: 1, quod: 1 };
  var COP = { is: 1, are: 1, est: 1, sunt: 1 };
  var IRREGULAR = { men: 'man', women: 'woman', people: 'person', children: 'child', hominem: 'homo', homines: 'homo', mulierem: 'mulier', animalia: 'animal' };

  function words(s) { return s.replace(/[,;:]/g, ' ').split(/\s+/).filter(Boolean); }
  function lower(w) { return w.toLowerCase(); }
  function verbForms(v) {          // "sees" also matches "see"
    var out = [v];
    if (/^[a-z]+$/.test(v)) { if (/(ch|sh|x|ss|o)es$/.test(v)) out.push(v.replace(/es$/, '')); else if (/ies$/.test(v)) out.push(v.replace(/ies$/, 'y')); else if (/s$/.test(v)) out.push(v.replace(/s$/, '')); }
    return out;
  }

  function parse(text, declared) {
    var notes = [], errors = [], terms = [], names = [], verbs = [], nouns = [];
    (declared || '').split(/[,;\n]+/).map(function (v) { return v.trim().toLowerCase(); }).filter(Boolean).forEach(function (v) {
      if (/\s+of$/.test(v)) nouns.push(v.replace(/\s+of$/, '')); else verbs.push(v);
    });
    var lowerText = ' ' + text.toLowerCase().replace(/[.,;:!?]/g, ' ') + ' ';
    function termIndex(raw, plural) {
      var n = raw.toLowerCase();
      if (IRREGULAR[n]) n = IRREGULAR[n];
      else if (plural && /^[a-z ]+$/.test(n) && /s$/.test(n) && !/(ss|us|is)$/.test(n)) n = n.replace(/ies$/, 'y').replace(/(ch|sh|x|ss)es$/, '$1').replace(/s$/, '');
      else if (/um$/.test(n) && lowerText.indexOf(' ' + n.replace(/um$/, 'us') + ' ') >= 0) n = n.replace(/um$/, 'us');      // asinum, asinus
      else if (/am$/.test(n) && lowerText.indexOf(' ' + n.replace(/am$/, 'a') + ' ') >= 0) n = n.replace(/am$/, 'a');
      else if (/em$/.test(n) && lowerText.indexOf(' ' + n.replace(/em$/, '') + ' ') >= 0) n = n.replace(/em$/, '');
      var i = terms.indexOf(n);
      if (i < 0) { terms.push(n); i = terms.length - 1; }
      return i;
    }
    function nameOf(raw) {
      var n = raw.replace(/um$/, function (m) { return lowerText.indexOf(' ' + raw.toLowerCase().replace(/um$/, 'us') + ' ') >= 0 ? 'us' : m; });
      for (var i = 0; i < names.length; i++) if (names[i].toLowerCase() === n.toLowerCase()) return names[i];
      names.push(n); return n;
    }
    function verbOf(w) {
      w = lower(w);
      for (var i = 0; i < verbs.length; i++) if (verbForms(verbs[i]).indexOf(w) >= 0) return verbs[i];
      return null;
    }
    var sentences = text.split(/[.;!?\n]+/).map(function (s) { return s.replace(/\s+/g, ' ').trim(); }).filter(Boolean);
    if (sentences.length < 2) return { ok: false, notes: notes, errors: [{ sentence: '', message: 'Write at least one premise and a conclusion, each as its own sentence.' }] };

    // A verb that was not declared: in a sentence with no copula, the word before the object's sign.
    sentences.forEach(function (s) {
      var w = words(s.replace(ERGO, '')).map(lower), i;
      if (w.some(function (x) { return COP[x]; })) return;
      for (i = 2; i < w.length; i++) if ((DET[w[i]] || REFL[w[i]]) && !DET[w[i - 1]] && !RELPRON[w[i - 1]] && !verbOf(w[i - 1]) && w[i - 1] !== 'not' && w[i - 1] !== 'non' && w[i - 1] !== 'of') {
        verbs.push(w[i - 1]); notes.push('I took “' + w[i - 1] + '” as a verb.');
      }
    });

    function sentence(raw) {
      var s = raw, mode = null, m, i, nvar = 0, pos = 0, toks, err = null;
      for (i = 0; i < MODES.length; i++) if ((m = MODES[i][0].exec(s))) { mode = MODES[i][1]; s = s.slice(m[0].length); break; }
      toks = words(s);
      function peek(k) { return pos + (k || 0) < toks.length ? lower(toks[pos + (k || 0)]) : null; }
      function fail(msg) { if (!err) err = msg; return null; }
      function stopsNoun(k) {
        var w = peek(k);
        return w === null || COP[w] || RELPRON[w] || verbOf(w) || w === 'does' || w === 'do' || w === 'non' || w === 'of' || w === 'to';
      }
      // a noun phrase: { name } | { refl } | { det, term | noun+of, rel }
      function NP() {
        var w = peek(), det, start, np;
        if (w === null) return fail('A noun phrase is missing.');
        if (REFL[w]) { pos++; return { refl: true }; }
        if (DET[w]) {
          det = DET[w]; pos++; start = pos;
          while (!stopsNoun()) pos++;
          if (pos === start) return fail('After “' + w + '” I expected a term.');
          var noun = toks.slice(start, pos).join(' '), plural = /^(all|omnes)$/.test(w);
          np = { det: det };
          if (peek() === 'of') {
            if (nouns.indexOf(noun.toLowerCase()) < 0) { nouns.push(noun.toLowerCase()); notes.push('I took “' + noun + ' of” as a relational noun.'); }
            pos++; np.noun = noun.toLowerCase(); np.of = NP();
          } else np.term = termIndex(noun, plural);
          if (RELPRON[peek()]) { pos++; np.rel = VP(); }
          return np;
        }
        start = pos;
        while (!stopsNoun()) pos++;
        if (pos === start) return fail('I expected a name or a term at “' + toks[pos] + '”.');
        return { name: nameOf(toks.slice(start, pos).join(' ')) };
      }
      // a verb phrase: { neg, verb, obj } | { neg, same, obj } | { neg, term } | { neg, noun, obj }
      function VP() {
        var w = peek(), neg = false, v;
        if (w === null) return fail('The sentence stops before its verb.');
        if (COP[w]) {
          pos++;
          if (peek() === 'not' || peek() === 'non') { neg = true; pos++; }
          if ((peek() === 'the' && peek(1) === 'same' && peek(2) === 'as') || (peek() === 'idem' && (peek(1) === 'quod' || peek(1) === 'qui'))) {
            pos += peek() === 'the' ? 3 : 2; return { neg: neg, same: true, obj: NP() };
          }
          if (peek() === 'identical' && peek(1) === 'to') { pos += 2; return { neg: neg, same: true, obj: NP() }; }
          if (peek() === 'a' || peek() === 'an') pos++;
          var start = pos;
          while (pos < toks.length && peek() !== 'of') pos++;
          if (pos === start) return fail('There is no predicate after the copula.');
          var pred = toks.slice(start, pos).join(' ');
          if (peek() === 'of') {
            if (nouns.indexOf(pred.toLowerCase()) < 0) { nouns.push(pred.toLowerCase()); notes.push('I took “' + pred + ' of” as a relational noun.'); }
            pos++; return { neg: neg, noun: pred.toLowerCase(), obj: NP() };
          }
          return { neg: neg, term: termIndex(pred, w === 'are' || w === 'sunt') };
        }
        if ((w === 'does' || w === 'do') && peek(1) === 'not') { neg = true; pos += 2; }
        else if (w === 'non') {
          if (peek(1) === 'est' || peek(1) === 'sunt') { pos++; toks.splice(pos + 1, 0, 'non'); return VP(); }
          neg = true; pos++;
        }
        v = verbOf(peek() || '');
        if (!v) return fail('I could not find a verb at “' + (toks[pos] || 'the end') + '”. List the verbs of the argument in the box for verbs.');
        pos++;
        return { neg: neg, verb: v, obj: NP() };
      }
      var subj = NP(), vp = err ? null : VP();
      if (!err && pos < toks.length) fail('I could not read “' + toks.slice(pos).join(' ') + '” at the end.');
      if (err) return { error: err };

      // the formula, with scope in the order of the words
      var N = function (p) { return { k: 'neg', p: p }; };
      function quant(np, subjRef, inSubject, body) {
        if (np.name) return body({ c: np.name });
        if (np.refl) return subjRef ? body(subjRef) : (fail('“Itself” has nothing to refer back to.'), body({ v: 0 }));
        var x = nvar++, ref = { v: x }, A, det = np.det === 'any' ? (inSubject ? 'all' : 'some') : np.det;
        if (np.noun) A = quant(np.of, ref, false, function (o) { return { k: 'r', R: np.noun, args: [ref, o] }; });
        else A = { k: 'pr', t: ref, P: { k: 'atom', a: np.term } };
        if (np.rel) A = { k: 'et', p: A, q: apply(np.rel, ref) };
        var B = body(ref);
        if (det === 'all') return N({ k: 'q', x: x, A: A, B: N(B) });
        if (det === 'no') return N({ k: 'q', x: x, A: A, B: B });
        if (det === 'the') return { k: 'iota', x: x, A: A, B: B };
        return { k: 'q', x: x, A: A, B: B };
      }
      function apply(v, s) {
        var f;
        if (v.verb) f = quant(v.obj, s, false, function (o) { return { k: 'r', R: v.verb, args: [s, o] }; });
        else if (v.same) f = quant(v.obj, s, false, function (o) { return { k: 'id', a: s, b: o }; });
        else if (v.noun) f = quant(v.obj, s, false, function (o) { return { k: 'r', R: v.noun, args: [s, o] }; });
        else f = { k: 'pr', t: s, P: { k: 'atom', a: v.term } };
        return v.neg ? N(f) : f;
      }
      var ast = quant(subj, null, true, function (s) { return apply(vp, s); });
      if (err) return { error: err };
      if (mode === 'nec') ast = N({ k: 'poss', p: N(ast) });
      else if (mode === 'imp') ast = N({ k: 'poss', p: ast });
      else if (mode === 'neg') ast = N(ast);
      else if (mode) ast = { k: mode, p: ast };
      return { ast: ast };
    }

    var conclIdx = -1, rows = [];
    sentences.forEach(function (s, i) {
      var m = ERGO.exec(s), body = m ? s.slice(m[0].length) : s;
      if (m) { if (conclIdx >= 0) errors.push({ sentence: s, message: 'There are two conclusions. Mark only one sentence with “therefore” or “ergo”.' }); conclIdx = i; }
      var r = sentence(body);
      if (r.error) errors.push({ sentence: s, message: r.error });
      rows.push({ ast: r.ast, text: body });
    });
    if (conclIdx < 0) { conclIdx = sentences.length - 1; notes.push('No sentence begins with “therefore” or “ergo”, so I took the last sentence as the conclusion.'); }
    if (errors.length) return { ok: false, errors: errors, notes: notes };
    if (names.length) notes.push('Read as names of individuals: ' + names.join(', ') + '.');
    notes.push('Where a sentence has two signs of quantity, the first has the wider scope.');
    return { ok: true, terms: terms, names: names, verbs: verbs.concat(nouns), prem: rows.filter(function (_, i) { return i !== conclIdx; }), concl: rows[conclIdx], notes: notes };
  }

  // Klima's notation
  var VARS = 'xyzwvu';
  function st(t) { return t.hasOwnProperty('c') ? t.c : (VARS[t.v] || 'x' + t.v); }
  function showTerm(P, voc) { return P.k === 'atom' ? voc.terms[P.a] : P.k + '(' + showTerm(P.p, voc) + ')'; }
  function show(f, voc) {
    switch (f.k) {
      case 'pr': return showTerm(f.P, voc) + ' ' + st(f.t);
      case 'r': return f.R + ' ' + f.args.map(st).join(' ');
      case 'id': return st(f.a) + ' = ' + st(f.b);
      case 'ex1': return 'E ' + st(f.a);
      case 'et': return show(f.p, voc) + ' & ' + show(f.q, voc);
      case 'poss': return '◇(' + show(f.p, voc) + ')';
      case 'olim': return 'P(' + show(f.p, voc) + ')';
      case 'fut': return 'F(' + show(f.p, voc) + ')';
      case 'q': return '(∃' + VARS[f.x] + '.' + show(f.A, voc) + ')(' + show(f.B, voc) + ')';
      case 'iota': return '(I' + VARS[f.x] + '.' + show(f.A, voc) + ')(' + show(f.B, voc) + ')';
      case 'neg':
        if (f.p.k === 'q' && f.p.B.k === 'neg') return '(∀' + VARS[f.p.x] + '.' + show(f.p.A, voc) + ')(' + show(f.p.B.p, voc) + ')';
        return '~(' + show(f.p, voc) + ')';
    }
    return '?';
  }

  // Lean
  function ident(s, used) {
    var raw = s.toLowerCase().replace(/[^a-z0-9_]/g, '') || 't';
    if (/^[0-9]/.test(raw)) raw = 't' + raw;
    var reserved = ['omnis', 'nullus', 'quidam', 'est', 'non', 'tantum', 'praeter', 'inquantum', 'at', 'in', 'end', 'by', 'fun', 'do', 'if', 'then', 'else', 'from', 'have', 'show', 'let', 'open', 'def', 'theorem', 'example', 'variable', 'vocabulum', 'import', 'res', 'x', 'y', 'of', 'is'];
    if (reserved.indexOf(raw) >= 0) raw += '_';
    while (used.indexOf(raw) >= 0) raw += '_';
    used.push(raw); return raw;
  }
  function lean(res, verdict) {
    var used = [], T = res.terms.map(function (t) { return ident(t, used); }), V = res.verbs.map(function (t) { return ident(t, used); }), Nn = res.names.map(function (t) { return ident(t, used); });
    function ls(t) { return t.hasOwnProperty('c') ? '(.par .' + Nn[res.names.indexOf(t.c)] + ')' : '(.var ' + t.v + ')'; }
    function lt(P) { return P.k === 'atom' ? T[P.a] : '(Trm.' + P.k + ' ' + lt(P.p) + ')'; }
    function lf(f) {
      switch (f.k) {
        case 'pr': return '(.praed ' + ls(f.t) + ' ' + lt(f.P) + ')';
        case 'r': return '(.duo .' + V[res.verbs.indexOf(f.R)] + ' ' + f.args.map(ls).join(' ') + ')';
        case 'id': return '(.idem ' + ls(f.a) + ' ' + ls(f.b) + ')';
        case 'et': return '(.et ' + lf(f.p) + ' ' + lf(f.q) + ')';
        case 'poss': return '(.possibile ' + lf(f.p) + ')';
        case 'olim': return '(.olim ' + lf(f.p) + ')';
        case 'fut': return '(.futurum ' + lf(f.p) + ')';
        case 'q': return '(.aliquis ' + f.x + ' ' + lf(f.A) + ' ' + lf(f.B) + ')';
        case 'iota': return '(.unicus ' + f.x + ' ' + lf(f.A) + ' ' + lf(f.B) + ')';
        case 'neg':
          if (f.p.k === 'q' && f.p.B.k === 'neg') return '(.quilibet ' + f.p.x + ' ' + lf(f.p.A) + ' ' + lf(f.p.B.p) + ')';
          return '(.neg ' + lf(f.p) + ')';
      }
      throw new Error(f.k);
    }
    var head = 'import Thomistica\nopen Thomistica\n\n' + (T.length ? 'vocabulum Res := ' + T.join(', ') + '\n' : 'abbrev Res := Empty\n')
      + (V.length ? 'inductive Verba | ' + V.join(' | ') + '\n' : 'abbrev Verba := Empty\n') + (Nn.length ? 'inductive Nomina | ' + Nn.join(' | ') + '\n' : 'abbrev Nomina := Empty\n') + '\n';
    var body = 'example :\n    ([' + res.prem.map(function (p) { return lf(p.ast); }).join(',\n      ') + '] : List (Frm Res Verba Nomina)) ⊨ₚ\n    ' + lf(res.concl.ast) + ' := by\n  polyadice';
    return head + (verdict === 'invalid' ? '-- This consequence fails. The tactic cannot prove it:\n' + body + '   -- error' : body);
  }
  return { parse: parse, show: show, lean: lean };
})();
if (typeof module !== 'undefined') module.exports = TPOL;
