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
  // words that begin a tensed or modal copula or verb
  var AUX = { did: 1, was: 1, were: 1, will: 1, can: 1, cannot: 1, must: 1, necessarily: 1, fuit: 1, fuerunt: 1, erit: 1, erunt: 1, potest: 1, possunt: 1, possibiliter: 1, necessario: 1 };
  // being as a predicate: 1 subsistent, 2 real, 3 in the widest sense, that of the copula
  var BEING = { being: 3, existent: 3, ens: 3, existens: 3, 'real being': 2, real: 2, 'ens reale': 2, subsistent: 1, 'subsistent being': 1, subsistens: 1, 'ens subsistens': 1 };
  var EXISTS = { exists: 3, exist: 3, existit: 3, exsistit: 3, subsists: 1, subsist: 1, subsistit: 1 };
  var SENSUS = { 1: 'primarius', 2: 'realis', 3: 'rationis' };
  var PREPS = { to: 1, from: 1, 'with': 1, 'for': 1, ad: 1, ab: 1, cum: 1 };
  var IRREGULAR = { men: 'man', women: 'woman', people: 'person', children: 'child', hominem: 'homo', homines: 'homo', mulierem: 'mulier', animalia: 'animal' };

  function words(s) { return s.replace(/[,;:]/g, ' ').split(/\s+/).filter(Boolean); }
  function lower(w) { return w.toLowerCase(); }
  // past tense and participle of the commoner irregular English verbs, by base form
  var IRREG = { see: 'saw/seen', give: 'gave/given', take: 'took/taken', know: 'knew/known', teach: 'taught/taught', make: 'made/made', write: 'wrote/written',
    hit: 'hit/hit', beat: 'beat/beaten', strike: 'struck/struck', bite: 'bit/bitten', eat: 'ate/eaten', find: 'found/found', hold: 'held/held', lead: 'led/led',
    send: 'sent/sent', buy: 'bought/bought', sell: 'sold/sold', bring: 'brought/brought', tell: 'told/told', hear: 'heard/heard', have: 'had/had', 'do': 'did/done',
    feed: 'fed/fed', keep: 'kept/kept', leave: 'left/left', meet: 'met/met', pay: 'paid/paid', read: 'read/read', say: 'said/said', seek: 'sought/sought',
    understand: 'understood/understood', win: 'won/won', choose: 'chose/chosen', draw: 'drew/drawn', drive: 'drove/driven', forgive: 'forgave/forgiven',
    hide: 'hid/hidden', ride: 'rode/ridden', steal: 'stole/stolen', throw: 'threw/thrown', wear: 'wore/worn', break: 'broke/broken', bear: 'bore/borne',
    beget: 'begot/begotten', build: 'built/built', catch: 'caught/caught', fight: 'fought/fought', lose: 'lost/lost', owe: 'owed/owed', rule: 'ruled/ruled' };
  // The forms of a verb given in the third person singular: { pres, past, part, pass }.  `given`
  // holds forms the reader was told ("sees/saw/seen", "videt/vidit/videtur").
  function verbForms(v, given) {
    var f = { pres: [v], past: [], part: [], pass: [] }, base, ir;
    given = given || {};
    if (/[aei]t$/.test(v) && !/s$/.test(v)) {                    // Latin: amat, amavit, amatur
      if (/at$/.test(v)) f.past.push(v.replace(/at$/, 'avit'));
      f.pass.push(v.replace(/t$/, 'tur'));
      if (given.past) f.past = [given.past];
      if (given.part) f.pass = [given.part];
      return f;
    }
    base = v;
    if (/^[a-z]+$/.test(v)) { if (/(ch|sh|x|ss|o)es$/.test(v)) base = v.replace(/es$/, ''); else if (/ies$/.test(v)) base = v.replace(/ies$/, 'y'); else if (/s$/.test(v)) base = v.replace(/s$/, ''); }
    if (base !== v) f.pres.push(base);
    ir = IRREG[base] ? IRREG[base].split('/') : null;
    var reg = /e$/.test(base) ? base + 'd' : /[^aeiou]y$/.test(base) ? base.replace(/y$/, 'ied') : base + 'ed';
    f.past.push(given.past || (ir ? ir[0] : reg));
    f.part.push(given.part || (given.past && !ir ? given.past : ir ? ir[1] : reg));
    return f;
  }

  function parse(text, declared) {
    var notes = [], errors = [], terms = [], names = [], verbs = [], nouns = [], prepOf = {}, given = {};
    (declared || '').split(/[,;\n]+/).map(function (v) { return v.trim().toLowerCase(); }).filter(Boolean).forEach(function (v) {
      var parts = v.replace(/\.\.\.|…/g, ' ').split(/\s+/).filter(Boolean);
      if (/\s+of$/.test(v)) nouns.push(v.replace(/\s+of$/, ''));
      else if (parts.length <= 2 && (parts.length === 1 || PREPS[parts[1]])) {      // "gives to", "sees/saw/seen"
        var fm = parts[0].split('/');
        verbs.push(fm[0]); given[fm[0]] = { past: fm[1], part: fm[2] };
        if (parts[1]) prepOf[fm[0]] = parts[1];
      }
      else verbs.push(v);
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
    // In Latin a name changes its ending with its case: Sortes, Sortem, a Sorte; Plato, Platonem.
    var latin = /\b(est|sunt|ergo|igitur|omnis|quidam|nullus|fuit|erit)\b/i.test(text);
    var ENDINGS = { '': 1, s: 1, m: 1, us: 1, um: 1, o: 1, i: 1, a: 1, am: 1, ae: 1, e: 1, es: 1, em: 1, is: 1, nem: 1, ne: 1, ni: 1, nis: 1 };
    function sameName(a, b) {
      a = a.toLowerCase(); b = b.toLowerCase();
      if (a === b) return true;
      if (!latin) return false;
      var k = 0; while (k < a.length && k < b.length && a[k] === b[k]) k++;
      return k >= 4 && ENDINGS[a.slice(k)] === 1 && ENDINGS[b.slice(k)] === 1;
    }
    function nameOf(raw) {
      for (var i = 0; i < names.length; i++) if (sameName(names[i], raw)) {
        if (names[i].toLowerCase() !== raw.toLowerCase()) {
          var msg = 'I took “' + raw + '” and “' + names[i] + '” to be one name in different cases.';
          if (notes.indexOf(msg) < 0) notes.push(msg);
        }
        return names[i];
      }
      names.push(raw); return raw;
    }
    // which verb a word is a form of, and which form: 'pres', 'past', 'part' or 'pass'
    function formOf(w, kinds) {
      w = lower(w);
      for (var i = 0; i < verbs.length; i++) {
        var f = verbForms(verbs[i], given[verbs[i]]);
        for (var k = 0; k < kinds.length; k++) if (f[kinds[k]].indexOf(w) >= 0) return { verb: verbs[i], kind: kinds[k] };
      }
      return null;
    }
    function verbOf(w) { var f = formOf(w, ['pres', 'past', 'part', 'pass']); return f ? f.verb : null; }
    var sentences = text.split(/[.;!?\n]+/).map(function (s) { return s.replace(/\s+/g, ' ').trim(); }).filter(Boolean);
    if (sentences.length < 2) return { ok: false, notes: notes, errors: [{ sentence: '', message: 'Write at least one premise and a conclusion, each as its own sentence.' }] };

    // A verb that was not declared: in a sentence with no copula, the word before the object's sign.
    sentences.forEach(function (s) {
      var w = words(s.replace(ERGO, '')).map(lower), i;
      if (w.some(function (x) { return COP[x] || x === 'was' || x === 'were' || x === 'be' || x === 'fuit' || x === 'erit' || x === 'esse'; })) return;
      for (i = 2; i < w.length; i++) if ((DET[w[i]] || REFL[w[i]]) && !DET[w[i - 1]] && !RELPRON[w[i - 1]] && !verbOf(w[i - 1]) && w[i - 1] !== 'not' && w[i - 1] !== 'non' && w[i - 1] !== 'of' && !PREPS[w[i - 1]] && !AUX[w[i - 1]] && verbs.indexOf(w[i - 1]) < 0) {
        verbs.push(w[i - 1]); notes.push('I took “' + w[i - 1] + '” as a verb.');
      }
    });

    function sentence(raw) {
      var s = raw, mode = null, m, i, nvar = 0, pos = 0, toks, err = null, prep = null, agentWords = {};
      for (i = 0; i < MODES.length; i++) if ((m = MODES[i][0].exec(s))) { mode = MODES[i][1]; s = s.slice(m[0].length); break; }
      toks = words(s);
      function peek(k) { return pos + (k || 0) < toks.length ? lower(toks[pos + (k || 0)]) : null; }
      function fail(msg) { if (!err) err = msg; return null; }
      function stopsNoun(k) {
        var w = peek(k);
        return w === null || COP[w] || AUX[w] || EXISTS[w] || RELPRON[w] || verbOf(w) || w === 'does' || w === 'do' || w === 'non' || w === 'of' || w === prep || agentWords[w] === 1;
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
          } else if (BEING[noun.toLowerCase()]) np.term = { k: 'ens', s: SENSUS[BEING[noun.toLowerCase()]] };      // some real being
          else np.term = termIndex(noun, plural);
          if (RELPRON[peek()]) { pos++; np.rel = VP(); }
          return np;
        }
        start = pos;
        while (!stopsNoun()) pos++;
        if (pos === start) return fail('I expected a name or a term at “' + toks[pos] + '”.');
        return { name: nameOf(toks.slice(start, pos).join(' ')) };
      }
      // a verb phrase: { neg, tense, verb, obj, obj2 } | { neg, tense, same, obj } | { neg, tense, term } | { neg, tense, noun, obj }
      // tense is null, 'olim', 'fut', 'poss' or 'nec'
      function eat() { for (var k = 0; k < arguments.length; k++) if (peek(k) !== arguments[k]) return false; pos += arguments.length; return true; }
      function copula() {          // -> { tense, neg } with the copula consumed, or null
        var save = pos, neg = false, t = null;
        if (eat('non')) neg = true;
        if (eat('is', 'necessarily') || eat('are', 'necessarily') || eat('necessarily', 'is') || eat('necessarily', 'are') || eat('must', 'be') || eat('necessario', 'est') || eat('necessario', 'sunt')) t = 'nec';
        else if (eat('is', 'not', 'necessarily') || eat('are', 'not', 'necessarily')) { t = 'nec'; neg = true; }
        else if (eat('can', 'not', 'be') || eat('cannot', 'be')) { t = 'poss'; neg = true; }
        else if (eat('can', 'be') || eat('potest', 'esse') || eat('possunt', 'esse') || eat('possibiliter', 'est') || eat('possibiliter', 'sunt')) t = 'poss';
        else if (eat('will', 'not', 'be')) { t = 'fut'; neg = true; }
        else if (eat('will', 'be') || eat('erit') || eat('erunt')) t = 'fut';
        else if (eat('was') || eat('were') || eat('fuit') || eat('fuerunt')) t = 'olim';
        else if (eat('is') || eat('are') || eat('est') || eat('sunt')) t = null;
        else { pos = save; return null; }
        if (eat('not')) neg = true;
        return { tense: t, neg: neg };
      }
      // the passive: the subject is what the verb is done to; "by" brings in the agent, and if
      // none is named something is understood to be the agent
      function passive(v, neg, tense, markers) {
        var outerPrep = prep, outerAgents = agentWords, out = { neg: neg, tense: tense, verb: v, passive: true, order: [] }, k;
        prep = prepOf[v] || 'to'; agentWords = markers;
        for (k = 0; k < 2 && !err; k++) {
          if (markers[peek()] === 1 && !out.agent) { pos++; out.agent = NP(); out.order.push('agent'); }
          else if (peek() === prep && !out.obj2) { pos++; out.obj2 = NP(); out.order.push('obj2'); }
        }
        prep = outerPrep; agentWords = outerAgents;
        return out;
      }
      function VP() {
        var w = peek(), neg = false, tense = null, v, c, out;
        if (w === null) return fail('The sentence stops before its verb.');
        c = copula();
        if (c) {
          if ((peek() === 'the' && peek(1) === 'same' && peek(2) === 'as') || (peek() === 'idem' && (peek(1) === 'quod' || peek(1) === 'qui'))) {
            pos += peek() === 'the' ? 3 : 2; return { neg: c.neg, tense: c.tense, same: true, obj: NP() };
          }
          if (peek() === 'identical' && peek(1) === 'to') { pos += 2; return { neg: c.neg, tense: c.tense, same: true, obj: NP() }; }
          var pf = formOf(peek() || '', ['part']);
          if (pf) { pos++; return passive(pf.verb, c.neg, c.tense, { by: 1 }); }              // is seen by
          if (peek() === 'a' || peek() === 'an') pos++;
          var start = pos;
          while (pos < toks.length && peek() !== 'of') pos++;
          if (pos === start) return { neg: c.neg, tense: c.tense, term: { k: 'ens', s: 'rationis' } };          // "Socrates is", "Sortes est"
          var pred = toks.slice(start, pos).join(' ');
          if (peek() !== 'of' && BEING[pred.toLowerCase()]) return { neg: c.neg, tense: c.tense, term: { k: 'ens', s: SENSUS[BEING[pred.toLowerCase()]] } };
          if (peek() === 'of') {
            if (nouns.indexOf(pred.toLowerCase()) < 0) { nouns.push(pred.toLowerCase()); notes.push('I took “' + pred + ' of” as a relational noun.'); }
            pos++; return { neg: c.neg, tense: c.tense, noun: pred.toLowerCase(), obj: NP() };
          }
          return { neg: c.neg, tense: c.tense, term: termIndex(pred, /^(are|were|sunt|fuerunt|erunt)$/.test(w)) };
        }
        if (eat('did', 'not')) { tense = 'olim'; neg = true; }
        else if (eat('does', 'not') || eat('do', 'not') || eat('non')) neg = true;
        else if (eat('will', 'not')) { tense = 'fut'; neg = true; }
        else if (eat('will')) tense = 'fut';
        else if (eat('can', 'not') || eat('cannot')) { tense = 'poss'; neg = true; }
        else if (eat('can')) tense = 'poss';
        else if (eat('must')) tense = 'nec';
        if (EXISTS[lower(peek() || '')]) { pos++; return { neg: neg, tense: tense, term: { k: 'ens', s: SENSUS[EXISTS[lower(toks[pos - 1])]] } }; }
        var vf = formOf(peek() || '', ['pres', 'past', 'pass']);
        if (!vf) return fail('I could not find a verb at “' + (toks[pos] || 'the end') + '”. List the verbs of the argument in the box for verbs.');
        v = vf.verb; pos++;
        if (vf.kind === 'past') { if (tense) return fail('“' + toks[pos - 1] + '” is a past form and cannot follow an auxiliary.'); tense = 'olim'; }      // saw, vidit
        if (vf.kind === 'pass') return passive(v, neg, tense, { a: 1, ab: 1 });                                                                      // videtur ab
        var outer = prep; prep = prepOf[v] || 'to';
        out = { neg: neg, tense: tense, verb: v, obj: NP() };
        if (!err && peek() === prep) { pos++; prep = outer; out.obj2 = NP(); }      // gives a donkey to Plato
        prep = outer;
        return out;
      }
      var subj = NP(), vp = err ? null : VP();
      if (!err && pos < toks.length) fail('I could not read “' + toks.slice(pos).join(' ') + '” at the end.');
      if (err) return { error: err };

      // the formula, with scope in the order of the words
      var N = function (p) { return { k: 'neg', p: p }; };
      // the subject of a past or future proposition is ampliated: what is or was S (Klima, AMPL §6)
      var amp = vp.tense === 'olim' || vp.tense === 'fut' ? vp.tense : null;
      function tp(x) { return typeof x === 'object' ? x : { k: 'atom', a: x }; }
      function quant(np, subjRef, inSubject, body) {
        if (np.name) return body({ c: np.name });
        if (np.refl) return subjRef ? body(subjRef) : (fail('“Itself” has nothing to refer back to.'), body({ v: 0 }));
        var x = nvar++, ref = { v: x }, A, det = np.det === 'any' ? (inSubject ? 'all' : 'some') : np.det;
        if (np.noun) A = quant(np.of, ref, false, function (o) { return { k: 'r', R: np.noun, args: [ref, o] }; });
        else if (np === subj && amp) A = { k: 'pr', t: ref, P: { k: 'vel', p: tp(np.term), q: { k: amp, p: tp(np.term) } } };
        else A = { k: 'pr', t: ref, P: tp(np.term) };
        if (np.rel) A = { k: 'et', p: A, q: apply(np.rel, ref) };
        var B = body(ref);
        if (det === 'all') return N({ k: 'q', x: x, A: A, B: N(B) });
        if (det === 'no') return N({ k: 'q', x: x, A: A, B: B });
        if (det === 'the') return { k: 'iota', x: x, A: A, B: B };
        return { k: 'q', x: x, A: A, B: B };
      }
      function apply(v, s) {
        var f, P;
        if (v.term !== undefined) {          // the copula with a term: the tense or mode goes on the predicate
          P = typeof v.term === 'object' ? v.term : { k: 'atom', a: v.term };
          if (v.tense === 'nec') P = { k: 'aliud', p: { k: 'poss', p: { k: 'aliud', p: P } } };
          else if (v.tense) P = { k: v.tense, p: P };
          f = { k: 'pr', t: s, P: P };
          return v.neg ? N(f) : f;
        }
        if (v.passive) {
          var rel = function (a, o2) { return { k: 'r', R: v.verb, args: o2 ? [a, s, o2] : [a, s] }; };
          var agent = function (body) {
            if (v.agent) return quant(v.agent, s, false, body);
            var x = nvar++, ref = { v: x };          // by something
            return { k: 'q', x: x, A: { k: 'id', a: ref, b: ref }, B: body(ref) };
          };
          if (!v.obj2) f = agent(function (a) { return rel(a); });
          else if (v.order[0] === 'obj2') f = quant(v.obj2, s, false, function (o2) { return agent(function (a) { return rel(a, o2); }); });
          else f = agent(function (a) { return quant(v.obj2, s, false, function (o2) { return rel(a, o2); }); });
        }
        else if (v.verb && v.obj2) f = quant(v.obj, s, false, function (o) { return quant(v.obj2, s, false, function (o2) { return { k: 'r', R: v.verb, args: [s, o, o2] }; }); });
        else if (v.verb) f = quant(v.obj, s, false, function (o) { return { k: 'r', R: v.verb, args: [s, o] }; });
        else if (v.same) f = quant(v.obj, s, false, function (o) { return { k: 'id', a: s, b: o }; });
        else if (v.noun) f = quant(v.obj, s, false, function (o) { return { k: 'r', R: v.noun, args: [s, o] }; });
        if (v.tense === 'nec') f = N({ k: 'poss', p: N(f) });
        else if (v.tense) f = { k: v.tense, p: f };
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
  function showTerm(P, voc) {
    if (P.k === 'atom') return voc.terms[P.a];
    if (P.k === 'ens') return ({ primarius: 'subsists', realis: 'real', rationis: 'is' })[P.s];
    if (P.k === 'vel') return '(' + showTerm(P.p, voc) + ' ∨ ' + showTerm(P.q, voc) + ')';
    if (P.k === 'aliud' && P.p.k === 'poss' && P.p.p.k === 'aliud') return '□(' + showTerm(P.p.p.p, voc) + ')';
    return ({ olim: 'P', fut: 'F', poss: '◇', aliud: '~', non: 'non-' })[P.k] + '(' + showTerm(P.p, voc) + ')';
  }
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
    function lt(P) {
      if (P.k === 'atom') return T[P.a];
      if (P.k === 'ens') return '(Trm.ens .' + P.s + ')';
      return '(Trm.' + ({ olim: 'olim', fut: 'futurum', poss: 'possibile', aliud: 'aliud', non: 'non', vel: 'vel' })[P.k] + ' ' + lt(P.p) + (P.q ? ' ' + lt(P.q) : '') + ')';
    }
    function lf(f) {
      switch (f.k) {
        case 'pr': return '(.praed ' + ls(f.t) + ' ' + lt(f.P) + ')';
        case 'r': return '(.' + (f.args.length === 3 ? 'tria' : 'duo') + ' .' + V[res.verbs.indexOf(f.R)] + ' ' + f.args.map(ls).join(' ') + ')';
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
