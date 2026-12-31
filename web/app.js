// The Thomistica argument form.  Plain JavaScript, no build step; needs checker.js loaded first.
(function () {
'use strict';
var MOODS = {
  'AAA-1':'Barbara','EAE-1':'Celarent','AII-1':'Darii','EIO-1':'Ferio','AAI-1':'Barbari','EAO-1':'Celaront',
  'EAE-2':'Cesare','AEE-2':'Camestres','EIO-2':'Festino','AOO-2':'Baroco','EAO-2':'Cesaro','AEO-2':'Camestrop',
  'AAI-3':'Darapti','IAI-3':'Disamis','AII-3':'Datisi','EAO-3':'Felapton','OAO-3':'Bocardo','EIO-3':'Ferison',
  'AAI-4':'Bramantip','AEE-4':'Camenes','IAI-4':'Dimaris','EAO-4':'Fesapo','EIO-4':'Fresison','AEO-4':'Camenop'
};
var WORDS = {
  la: { ergo:'Ergo',
    form: { A:'Omnis', E:'Nullus', I:'Quidam', O:'Quidam … non', S:'— (singularis)', N:'— … non (singularis)', T:'Tantum', X:'Omnis … praeter', R:'Omnis … inquantum' },
    cop: { est:'est', fuit:'fuit', erit:'erit', poss:'possibiliter est', nec:'necessario est' },
    copNeg: { est:'non est', fuit:'non fuit', erit:'non erit', poss:'non possibiliter est', nec:'non necessario est' },
    mode: { none:'—', nec:'Necesse est:', poss:'Possibile est:', imp:'Impossibile est:', olim:'Fuit ita:', fut:'Erit ita:', neg:'Non:' },
    praeter:'praeter', inquantum:'inquantum' },
  en: { ergo:'Therefore',
    form: { A:'Every', E:'No', I:'Some', O:'Some … not', S:'— (singular)', N:'— … not (singular)', T:'Only', X:'Every … except', R:'Every … in so far as' },
    cop: { est:'is', fuit:'was', erit:'will be', poss:'can be', nec:'necessarily is' },
    copNeg: { est:'is not', fuit:'was not', erit:'will not be', poss:'cannot be', nec:'is not necessarily' },
    mode: { none:'—', nec:'It is necessary that', poss:'It is possible that', imp:'It is impossible that', olim:'It was the case that', fut:'It will be the case that', neg:'It is not the case that' },
    praeter:'except', inquantum:'in so far as it is' }
};
var FORMS = ['A','E','I','O','S','N','T','X','R'], COPS = ['est','fuit','erit','poss','nec'], MODES = ['none','nec','poss','imp','olim','fut','neg'];
// a row is { mode, form, s, p, cop, x }.  S and N are the singular affirmative and negative: in the
// logic they are I and O, with the subject declared a singular term (true of at most one thing).
function kind(f) { return f === 'S' ? 'I' : f === 'N' ? 'O' : f; }
function isSing(r) { return r.form === 'S' || r.form === 'N'; }
function R(form, s, p, more) { var r = { mode:'none', form:form, s:s, p:p, cop:'est', x:'0' }; if (more) for (var k in more) r[k] = more[k]; return r; }
var PRESETS = [
  { label:'Barbara', terms:['homo','animal','substantia'], prem:[R('A','1','2'),R('A','0','1')], concl:R('A','0','2') },
  { label:'Undistributed middle', terms:['homo','animal','equus'], prem:[R('A','0','1'),R('A','2','1')], concl:R('A','2','0') },
  { label:'Only', terms:['homo','risibilis'], prem:[R('T','0','1')], concl:R('A','1','0') },
  { label:'Composite and divided', terms:['sedens','stans'], prem:[R('I','0','1',{cop:'poss'})], concl:R('I','0','1',{mode:'poss'}) },
  { label:'Past tense', terms:['homo','albus'], prem:[R('I','0','1',{mode:'olim'})], concl:R('I','0','1',{cop:'fuit'}) },
  { label:'Expository', terms:['Socrates','homo','albus'], sing:[true,false,false], prem:[R('S','0','2'),R('S','0','1')], concl:R('I','1','2') },
  { label:'Inherence', terms:['Socrates','albus'], sing:[true,false], abs:['','albedo'], prem:[R('S','0','1')], concl:R('S','1^0','E3') },
  { label:'Senses of being', terms:['caecitas','homo'], prem:[R('I','0','E3')], concl:R('I','0','E2') },
  { label:'Essential', terms:['Socrates','homo'], sing:[true,false], ess:[false,true], prem:[R('S','0','1'),R('S','0','E2',{cop:'fuit'})], concl:R('S','0','1',{cop:'fuit'}) },
  { label:'Simple', terms:['Deus','bonus'], abs:['deitas',''], simp:[true,false], prem:[R('I','0','E3')], concl:R('A','0','0^') },
  { label:'Empty subject', terms:['chimaera','animal'], prem:[R('E','0','1')], concl:R('A','0','1!') }
];
// A term in a row is "2" (term 2), "2!" (non-), "2^" (its abstract counterpart: whiteness),
// "2^0" (the whiteness of term 0), or "E1", "E2", "E3": being as subsistent, as real, and in the
// widest sense, that of the copula.
var SENSUS = { 1:'primarius', 2:'realis', 3:'rationis' };
var ENS = { la: { 1:'subsistens', 2:'ens reale', 3:'ens' }, en: { 1:'a subsistent being', 2:'a real being', 3:'a being' } };
function parseTerm(v) {
  var m;
  if ((m = /^E([123])$/.exec(v))) return { atom:-1, ens:parseInt(m[1], 10), neg:false };
  if ((m = /^(\d+)\^(\d*)$/.exec(v))) return { atom:parseInt(m[1], 10), abs:true, of:m[2] === '' ? -1 : parseInt(m[2], 10), neg:false };
  return { atom: parseInt(v, 10), neg: v.charAt(v.length - 1) === '!' };
}
function isSpecial(v) { var t = parseTerm(v); return !!(t.ens || t.abs); }
function termAst(v) {
  var t = parseTerm(v), a = { k:'atom', a:t.atom };
  if (t.ens) return { k:'ens', s:SENSUS[t.ens] };
  if (t.abs) return t.of < 0 ? { k:'abs', a:t.atom } : { k:'absDe', a:t.atom, s:{ k:'atom', a:t.of } };
  return t.neg ? { k:'non', p:a } : a;
}
function rowAst(r) {
  var S = termAst(r.s), P = termAst(r.p), X = termAst(r.x), F = kind(r.form), f;
  function al(p) { return { k:'aliud', p:p }; }
  function et(p, q) { return { k:'et', p:p, q:q }; }
  function c(k, s, p) { return { k:k, s:s, p:p }; }
  if (r.form === 'T') f = et(c('I', S, P), c('E', al(S), P));
  else if (r.form === 'X') f = et(c('A', et(S, al(X)), P), et(c('A', X, S), c('E', X, P)));
  else if (r.form === 'R') f = et(c('A', S, P), et(c('A', S, X), et(c('A', X, P), { k:'si', p:c('I', X, X), q:c('A', X, P) })));
  else if (r.cop === 'fuit') f = c(F, { k:'vel', p:S, q:{ k:'olim', p:S } }, { k:'olim', p:P });
  else if (r.cop === 'erit') f = c(F, { k:'vel', p:S, q:{ k:'fut', p:S } }, { k:'fut', p:P });
  else if (r.cop === 'poss') f = c(F, S, { k:'poss', p:P });
  else if (r.cop === 'nec') f = c(F, S, al({ k:'poss', p:al(P) }));
  else f = c(F, S, P);
  if (r.mode === 'nec') return { k:'neg', p:{ k:'poss', p:{ k:'neg', p:f } } };
  if (r.mode === 'poss') return { k:'poss', p:f };
  if (r.mode === 'imp') return { k:'neg', p:{ k:'poss', p:f } };
  if (r.mode === 'olim') return { k:'olim', p:f };
  if (r.mode === 'fut') return { k:'fut', p:f };
  if (r.mode === 'neg') return { k:'neg', p:f };
  return f;
}
function isCat(r) { var f = kind(r.form); return f === 'A' || f === 'E' || f === 'I' || f === 'O'; }
function isNeg(r) { return kind(r.form) === 'O'; }
// the terms taken as singular: those ticked, and the subject of every singular proposition
function singulars() {
  var on = state.terms.map(function (_, i) { return !!state.sing[i]; });
  state.prem.concat([state.concl]).forEach(function (r) { if (isSing(r) && !isSpecial(r.s)) on[parseTerm(r.s).atom] = true; });
  return on;
}
function usesNon(r) { return r.s.indexOf('!') >= 0 || r.p.indexOf('!') >= 0 || (!isCat(r) && r.form !== 'T' && r.x.indexOf('!') >= 0); }


function usesSpecial(r) { return isSpecial(r.s) || isSpecial(r.p) || (!isCat(r) && r.form !== 'T' && isSpecial(r.x)); }
var state = { sing:[], abs:[], ess:[], simp:[], lang:'la', terms:PRESETS[0].terms.slice(), prem:PRESETS[0].prem.map(function (r) { return Object.assign({}, r); }),
  concl:Object.assign({}, PRESETS[0].concl), result:null, copied:false };

function esc(s) { return String(s).replace(/[&<>"']/g, function (c) { return { '&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;' }[c]; }); }
function plainName(i) { return (state.terms[i] || '').trim() || ('term ' + (i + 1)); }
function absName(i) { return (state.abs[i] || '').trim(); }
function termName(v) {
  var t = parseTerm(v), n;
  if (t.ens) return ENS[state.lang][t.ens];
  n = plainName(t.atom);
  if (t.abs) return t.of < 0 ? absName(t.atom) : (state.lang === 'la' ? absName(t.atom) + ' eius quod est ' + plainName(t.of) : 'the ' + absName(t.atom) + ' of ' + plainName(t.of));
  return t.neg ? 'non-' + n : n;
}
function sentence(r, lang) {
  var w = WORDS[lang], s = termName(r.s), p = termName(r.p), x = termName(r.x), body;
  if (r.form === 'T') body = w.form.T + ' ' + s + ' ' + w.cop.est + ' ' + p;
  else if (r.form === 'X') body = w.form.A + ' ' + s + ' ' + w.praeter + ' ' + x + ' ' + w.cop.est + ' ' + p;
  else if (r.form === 'R') body = lang === 'la' ? 'Omnis ' + s + ' inquantum ' + x + ' est ' + p : 'Every ' + s + ', in so far as it is ' + x + ', is ' + p;
  else if (r.form === 'O') body = w.form.I + ' ' + s + ' ' + w.copNeg[r.cop] + ' ' + p;
  else if (isSing(r)) body = s + ' ' + (r.form === 'N' ? w.copNeg : w.cop)[r.cop] + ' ' + p;
  else body = w.form[r.form] + ' ' + s + ' ' + w.cop[r.cop] + ' ' + p;
  if (r.mode === 'none') return body;
  return w.mode[r.mode] + ' ' + body.charAt(0).toLowerCase() + body.slice(1);
}
function leanIdent(i) {
  var raw = (state.terms[i] || '').trim().toLowerCase().replace(/[^a-z0-9_]/g, '');
  if (!raw || /^[0-9]/.test(raw)) raw = 't' + (i + 1);
  var reserved = ['omnis','nullus','quidam','est','non','tantum','praeter','inquantum','at','in','end','by','fun','do','if','then','else','from','have','show','let','open','def','theorem','example','variable','vocabulum','import','res'];
  if (reserved.indexOf(raw) >= 0) raw = raw + '_';
  for (var j = 0; j < i; j++) if (leanIdent(j) === raw) return raw + (i + 1);
  return raw;
}
function leanTerm(v) {
  var t = parseTerm(v), n;
  if (t.ens) return '(Trm.ens .' + SENSUS[t.ens] + ')';
  n = leanIdent(t.atom);
  if (t.abs) return t.of < 0 ? '(Trm.abs .' + n + ')' : '(Trm.absDe .' + n + ' ' + leanIdent(t.of) + ')';
  return t.neg ? 'non-' + n : n;
}
function leanArg(v) { var t = leanTerm(v); return t.indexOf('non-') === 0 ? '(' + t + ')' : t; }
function leanProp(r) {
  var s = leanTerm(r.s), p = leanTerm(r.p), x = leanTerm(r.x), sa = leanArg(r.s), pa = leanArg(r.p), body;
  var q = { A:'omnis ', E:'nullus ', I:'quidam ', O:'quidam ' }[kind(r.form)], cop = isNeg(r) ? ' non est ' : ' est ';
  if (r.form === 'T') body = 'tantum ' + s + ' est ' + p;
  else if (r.form === 'X') body = 'omnis ' + s + ' praeter ' + x + ' est ' + p;
  else if (r.form === 'R') body = 'omnis ' + s + ' inquantum ' + x + ' est ' + p;
  else if (r.cop === 'fuit') body = q + '(Trm.vel ' + sa + ' (Trm.olim ' + sa + '))' + cop + '(Trm.olim ' + pa + ')';
  else if (r.cop === 'erit') body = q + '(Trm.vel ' + sa + ' (Trm.futurum ' + sa + '))' + cop + '(Trm.futurum ' + pa + ')';
  else if (r.cop === 'poss') body = q + s + cop + '(Trm.possibile ' + pa + ')';
  else if (r.cop === 'nec') body = q + s + cop + '(Trm.necessario ' + pa + ')';
  else body = q + s + cop + p;
  var wrap = { nec:['Prp.necesse (', ')'], poss:['Prp.possibile (', ')'], imp:['Prp.neg (Prp.possibile (', '))'], olim:['Prp.olim (', ')'], fut:['Prp.futurum (', ')'], neg:['Prp.neg (', ')'] }[r.mode];
  return wrap ? wrap[0] + body + wrap[1] : body;
}
function ticked(list) { var out = []; state.terms.forEach(function (_, i) { if (list[i]) out.push(i); }); return out; }
function leanText(verdict) {
  var names = state.terms.map(function (_, i) { return leanIdent(i); });
  var claim = '[' + state.prem.map(leanProp).join(',\n     ') + '] ⊨\n    ' + leanProp(state.concl);
  var head = 'import Thomistica\nopen Thomistica\n\nvocabulum Res := ' + names.join(', ') + '\n\n';
  var sg = singulars(), hyps = [], decl = [], steps = [], notes = [];
  sg.forEach(function (on, i) { if (on) { hyps.push('h' + (i + 1)); decl.push('(h' + (i + 1) + ' : M.Singularis ' + names[i] + ')'); } });
  if (hyps.length) notes.push('-- ' + hyps.length + (hyps.length === 1 ? ' term is' : ' terms are') + ' taken as singular: true of at most one thing.');
  // essential and simple terms are assumptions too; their consequences are put before the tactic
  ticked(state.ess).forEach(function (i) { decl.push('(e' + (i + 1) + ' : M.Essentialis .' + names[i] + ')'); steps.push('have e' + (i + 1) + "' := e" + (i + 1) + '.consequens'); notes.push('-- ' + names[i] + ' is assumed essential to whatever it is ever true of.'); });
  ticked(state.simp).forEach(function (i) { decl.push('(s' + (i + 1) + ' : M.TerminusSimplex .' + names[i] + ')'); steps.push('have s' + (i + 1) + "' := s" + (i + 1) + '.consequens'); notes.push('-- ' + names[i] + ' is assumed simple: what it signifies in a thing is that thing, and its being.'); });
  if (hyps.length) steps.push('unfold Model.Singularis at ' + hyps.join(' '));
  if (decl.length) {
    // the assumptions enter as hypotheses on the model; a singular proposition is written with quidam
    var body = 'example (M : Model Res) ' + decl.join(' ') + ' :\n    M.Sequitur [' + state.prem.map(leanProp).join(',\n     ') + ']\n    (' + leanProp(state.concl) + ') := by\n  ' + steps.concat(['scholastice']).join('\n  ');
    return head + notes.join('\n') + '\n' + (verdict === 'invalid' ? '-- This consequence fails. The tactic cannot prove it:\n' + body + '   -- error' : body);
  }
  if (verdict === 'invalid') return head + '-- This consequence fails. The tactic cannot prove it:\nexample :\n    ' + claim + ' := by\n  scholastice   -- error';
  return head + 'example :\n    ' + claim + ' := by\n  scholastice';
}
function mood() {
  var rows = state.prem.concat([state.concl]);
  if (state.prem.length !== 2) return null;
  for (var k = 0; k < rows.length; k++) if (!isCat(rows[k]) || rows[k].cop !== 'est' || rows[k].mode !== 'none' || usesNon(rows[k]) || usesSpecial(rows[k])) return null;
  function pr(r) { return { form:r.form, s:parseTerm(r.s).atom, p:parseTerm(r.p).atom }; }
  var c = pr(state.concl), a = pr(state.prem[0]), b = pr(state.prem[1]), S = c.s, P = c.p;
  if (S === P) return null;
  var maj = a, min = b, swapped = false;
  function has(x, t) { return x.s === t || x.p === t; }
  if (!(has(a, P) && has(b, S))) { if (has(b, P) && has(a, S)) { maj = b; min = a; swapped = true; } else return null; }
  var M = maj.s === P ? maj.p : maj.s;
  if (M === S || M === P || !has(min, M) || !has(min, S) || !has(maj, M)) return null;
  var fig = maj.s === M ? (min.p === M ? 1 : 3) : (min.p === M ? 2 : 4);
  var name = MOODS[maj.form + min.form + c.form + '-' + fig];
  return name ? { name: name, fig: fig, swapped: swapped } : null;
}
function runCheck() {
  var prem = state.prem.map(rowAst), concl = rowAst(state.concl), sg = singulars(), list = [], r;
  sg.forEach(function (on, i) { if (on) list.push(i); });
  var assume = ticked(state.ess).length + ticked(state.simp).length > 0;
  r = TC.check(prem, concl, { singular: list, essential: ticked(state.ess), simple: ticked(state.simp) });
  if (r.verdict === 'invalid' && !assume && !state.prem.concat([state.concl]).some(usesSpecial)) {
    // prefer a case in which everything exists, when that still refutes the consequence
    var m = { nThings: r.model.nThings, nTimes: r.model.nTimes, facts: Object.assign({}, r.model.facts) };
    for (var u = 0; u < m.nThings; u++) for (var t = 0; t < m.nTimes; t++) m.facts['c|' + u + '|' + t] = true;
    var ok = true;
    for (var i = 0; i < prem.length; i++) if (!TC.verum(m, prem[i], 0)) ok = false;
    if (!TC.respects(m, list.reduce(function (o, a) { o[a] = true; return o; }, {}))) ok = false;
    if (ok && !TC.verum(m, concl, 0)) r.model = m;
  }
  state.result = r; state.copied = false;
}

// ---------- rendering ----------
function options(list, selected) {
  return list.map(function (o) { return '<option value="' + esc(o.value) + '"' + (o.value === selected ? ' selected' : '') + '>' + esc(o.label) + '</option>'; }).join('');
}
function termOptions() {
  var out = [];
  state.terms.forEach(function (_, i) { out.push({ value: '' + i, label: termName('' + i) }); });
  state.terms.forEach(function (_, i) { out.push({ value: i + '!', label: termName(i + '!') }); });
  state.terms.forEach(function (_, i) {
    if (!absName(i)) return;
    out.push({ value: i + '^', label: termName(i + '^') });
    state.terms.forEach(function (_, j) { if (j !== i) out.push({ value: i + '^' + j, label: termName(i + '^' + j) }); });
  });
  [3, 2, 1].forEach(function (n) { out.push({ value: 'E' + n, label: termName('E' + n) }); });
  return out;
}
function renderTerms() {
  var forced = state.terms.map(function () { return false; });
  state.prem.concat([state.concl]).forEach(function (r) { if (isSing(r) && !isSpecial(r.s)) forced[parseTerm(r.s).atom] = true; });
  var h = state.terms.map(function (name, i) {
    return '<div class="term"><input class="field" type="text" aria-label="Term ' + (i + 1) + '" data-term="' + i + '" value="' + esc(name) + '">'
      + '<input class="field abs" type="text" aria-label="Abstract form of term ' + (i + 1) + '" placeholder="abstract form" data-abs="' + i + '" value="' + esc(state.abs[i] || '') + '">'
      + '<label class="sing"><input type="checkbox" data-sing="' + i + '"' + (state.sing[i] || forced[i] ? ' checked' : '') + (forced[i] ? ' disabled' : '') + '> singular</label>'
      + '<label class="sing"><input type="checkbox" data-ess="' + i + '"' + (state.ess[i] ? ' checked' : '') + '> essential</label>'
      + '<label class="sing"><input type="checkbox" data-simp="' + i + '"' + (state.simp[i] ? ' checked' : '') + '> simple</label>'
      + (state.terms.length > 2 ? '<button type="button" class="btn small" data-act="rmterm" data-i="' + i + '" aria-label="Remove term ' + (i + 1) + '">Remove</button>' : '') + '</div>';
  }).join('');
  if (state.terms.length < 5) h += '<button type="button" class="btn" data-act="addterm">Add a term</button>';
  document.getElementById('terms').innerHTML = h;
}
function renderRow(r, idx, isConcl) {
  var w = WORDS[state.lang], tops = termOptions(), id = isConcl ? 'c' : '' + idx;
  var label = isConcl ? w.ergo : (state.prem.length === 1 ? 'Premise' : 'Premise ' + (idx + 1));
  function sel(key, list, aria) { return '<select class="field" data-row="' + id + '" data-key="' + key + '" aria-label="' + esc(label + ': ' + aria) + '">' + options(list, r[key]) + '</select>'; }
  var sent = sentence(r, state.lang);
  var h = '<div class="row' + (isConcl ? ' concl' : '') + '"><div class="rowlabel">' + esc(label) + '</div><div class="controls">';
  h += sel('mode', MODES.map(function (m) { return { value:m, label:w.mode[m] }; }), 'mode of the whole proposition');
  h += sel('form', FORMS.map(function (f) { return { value:f, label:w.form[f] }; }), 'form');
  h += sel('s', tops, 'subject');
  if (r.form === 'X' || r.form === 'R') h += '<span class="word">' + esc(r.form === 'X' ? w.praeter : w.inquantum) + '</span>' + sel('x', tops, 'third term');
  if (isCat(r)) h += sel('cop', COPS.map(function (c) { return { value:c, label:(isNeg(r) ? w.copNeg : w.cop)[c] }; }), 'copula');
  else h += '<span class="word">' + esc(w.cop.est) + '</span>';
  h += sel('p', tops, 'predicate');
  if (!isConcl && state.prem.length > 1) h += '<button type="button" class="btn small" data-act="rmprem" data-i="' + idx + '" aria-label="Remove ' + esc(label) + '">Remove</button>';
  h += '</div><div class="sentence">' + esc((isConcl ? w.ergo + ', ' + (isSing(r) && r.mode === 'none' ? sent : sent.charAt(0).toLowerCase() + sent.slice(1)) : sent) + '.') + '</div></div>';
  return h;
}
function renderArgument() {
  var h = state.prem.map(function (r, i) { return renderRow(r, i, false); }).join('') + renderRow(state.concl, 0, true);
  document.getElementById('rows').innerHTML = h;
  document.getElementById('addprem').hidden = state.prem.length >= 4;
  document.getElementById('lang-la').className = 'btn' + (state.lang === 'la' ? ' on' : '');
  document.getElementById('lang-en').className = 'btn' + (state.lang === 'en' ? ' on' : '');
  document.getElementById('lang-la').setAttribute('aria-pressed', state.lang === 'la');
  document.getElementById('lang-en').setAttribute('aria-pressed', state.lang === 'en');
}
function renderResult() {
  var el = document.getElementById('result'), res = state.result, lang = state.lang, h = '';
  if (!res) { el.innerHTML = ''; return; }
  if (state.pol) { renderPolResult(res); return; }
  if (res.verdict === 'valid') {
    var md = mood();
    h += '<section class="panel valid"><div class="eyebrow">Valet consequentia</div><h2>The conclusion follows.</h2>'
      + '<p>There is no case in which these premises are true and the conclusion false, at any time or in any possible situation. '
      + (ticked(state.ess).length + ticked(state.simp).length ? 'It holds on what you have assumed: ' + ticked(state.ess).map(function (i) { return '<em>' + esc(plainName(i)) + '</em> is essential' }).concat(ticked(state.simp).map(function (i) { return '<em>' + esc(plainName(i)) + '</em> is simple'; })).join(', ') + '. Without that it may fail.'
        : 'The consequence is formal: it holds whatever the terms signify.') + '</p>'
      + (md ? '<p class="mood">A syllogism in ' + md.name + ', ' + ['first','second','third','fourth'][md.fig - 1] + ' figure' + (md.swapped ? ', with the minor premise stated first.' : '.') + '</p>' : '') + '</section>';
  } else if (res.verdict === 'invalid') {
    var m = res.model, letters = ['a','b','c','d','e','f'], rowsAll = state.prem.concat([state.concl]), special = rowsAll.some(usesSpecial), showExists = special || rowsAll.some(usesNon);
    var uses = function (n) { return rowsAll.some(function (r) { return [r.s, r.p, r.x].some(function (v) { return parseTerm(v).ens === n; }); }); };
    var heads = state.terms.map(function (_, i) { return termName('' + i); });
    var absCols = state.terms.map(function (_, i) { return i; }).filter(function (i) { return m.forms && m.forms[i] && absName(i); });
    absCols.forEach(function (i) { heads.push(absName(i)); });
    if (showExists) heads.push(special ? (lang === 'la' ? 'est' : 'is') : 'exists');
    var assume = ticked(state.ess).length + ticked(state.simp).length > 0, showReal = assume || uses(2) || uses(1);
    if (assume && !showExists) { showExists = true; heads.push(lang === 'la' ? 'est' : 'is'); }
    if (showReal) heads.push(lang === 'la' ? 'ens reale' : 'real');
    if (uses(1)) heads.push(lang === 'la' ? 'subsistit' : 'subsists');
    function tname(t) { return t === 0 ? 'now' : 'time ' + (t + 1); }
    function cell(yes) { return '<td class="' + (yes ? 'yes' : 'no') + '">' + (yes ? 'yes' : 'no') + '</td>'; }
    var size = m.nThings === 0 ? 'Suppose nothing at all falls under any of the terms.'
      : (m.nThings === 1 ? 'Suppose there is just one thing' : 'Suppose there are just ' + m.nThings + ' things')
        + (m.nTimes > 1 ? ', considered at ' + m.nTimes + ' times or situations, as described below.' : ', as described below.');
    h += '<section class="panel invalid"><div class="eyebrow">Non valet consequentia</div><h2>The conclusion does not follow.</h2><p>' + size + ' Then every premise is true and the conclusion is false:</p>';
    for (var t = 0; t < m.nTimes && m.nThings > 0; t++) {
      var rel = [];
      for (var o = 0; o < m.nTimes; o++) {
        if (o !== t && m.facts['b|' + t + '|' + o] === true) rel.push('before ' + tname(o));
        if (o !== t && m.facts['b|' + o + '|' + t] === true) rel.push('after ' + tname(o));
      }
      if (m.facts['b|' + t + '|' + t] === true) rel.push('before itself');
      h += '<div class="time"><h3>' + (t === 0 ? (m.nTimes > 1 ? 'Now' : 'The case') : 'Time ' + (t + 1)) + '</h3>'
        + (t === 0 ? '' : '<span class="note">' + (rel.length ? rel.join(', ') : 'another possible situation, neither before nor after') + '</span>') + '</div>';
      h += '<div class="scroll"><table><thead><tr><th scope="col">Thing</th>' + heads.map(function (n) { return '<th scope="col">' + esc(n) + '</th>'; }).join('') + '</tr></thead><tbody>';
      for (var u = 0; u < m.nThings; u++) {
        h += '<tr><th scope="row">' + (letters[u] || 'x' + u) + '</th>' + state.terms.map(function (_, i) { return cell(m.facts['a|' + i + '|' + u + '|' + t] === true); }).join('')
          + absCols.map(function (i) { return cell(TC.trueOf(m, { k:'abs', a:i }, t, u)); }).join('')
          + (showExists ? cell(m.facts['c|' + u + '|' + t] === true) : '')
          + (showReal ? cell(m.facts['e|' + u + '|' + t] === true) : '') + (uses(1) ? cell(m.facts['s|' + u + '|' + t] === true) : '') + '</tr>';
      }
      h += '</tbody></table></div>';
      // what each term with an abstract form signifies in each thing
      var sig = [];
      Object.keys(m.facts).sort().forEach(function (key) {
        var k = key.split('|');
        if (k[0] !== 'g' || m.facts[key] !== true || parseInt(k[3], 10) !== t || !absName(parseInt(k[1], 10))) return;
        var of = letters[k[2]] || 'x' + k[2], what = letters[k[4]] || 'x' + k[4];
        sig.push('the <em>' + esc(absName(parseInt(k[1], 10))) + '</em> of ' + of + ' is ' + (k[2] === k[4] ? 'itself' : what) + (m.facts['c|' + k[4] + '|' + t] === true ? '' : ', which is not'));
      });
      if (sig.length) h += '<div class="pairs">' + sig.join(' · ') + '</div>';
    }
    h += '<div class="lines">' + state.prem.map(function (r) { return '<div><span class="tv true">True</span><span class="s">' + esc(sentence(r, lang)) + '.</span></div>'; }).join('')
      + '<div><span class="tv false">False</span><span class="s">' + esc(sentence(state.concl, lang)) + '.</span></div></div></section>';
  } else {
    h += '<section class="panel unknown"><div class="eyebrow">Non liquet</div><h2>Not decided here.</h2>'
      + '<p>No case against the consequence was found among those with up to five things and four times, but the search could not be completed, so this is not a proof. The Lean statement below can settle it.</p></section>';
  }
  var note = res.verdict === 'invalid' ? 'In the Thomistica library this statement is rejected: the tactic reports an error, because no proof exists.'
    : (res.verdict === 'valid' ? 'Paste this into a file in the Thomistica library. Lean accepts it once the tactic finds the proof, as it does for most forms; a few valid forms need a proof written by hand.'
      : 'Paste this into a file in the Thomistica library. If Lean accepts it, the consequence holds.');
  h += '<section class="lean"><div class="leanhead"><h2>The same claim in Lean</h2><button type="button" class="btn small" data-act="copy">' + (state.copied ? 'Copied' : 'Copy') + '</button></div>'
    + '<p>' + note + '</p><pre>' + esc(leanText(res.verdict)) + '</pre></section>';
  el.innerHTML = h;
}
// ---------- relational arguments (polyadic.js) ----------
function renderPol() {
  var p = state.pol;
  document.getElementById('polcard').hidden = !p;
  document.getElementById('termscard').hidden = !!p;
  document.getElementById('argcard').hidden = !!p;
  if (!p) return;
  function row(r, label, isConcl) {
    return '<div class="row' + (isConcl ? ' concl' : '') + '"><div class="rowlabel">' + esc(label) + '</div><div class="sentence">' + esc(r.text) + '.</div>'
      + '<div class="formula">' + esc(TPOL.show(r.ast, p)) + '</div></div>';
  }
  document.getElementById('polrows').innerHTML = p.prem.map(function (r, i) { return row(r, p.prem.length === 1 ? 'Premise' : 'Premise ' + (i + 1), false); }).join('')
    + row(p.concl, 'Therefore', true);
}
function renderPolResult(res) {
  var p = state.pol, h = '', letters = ['a','b','c','d','e','f','g','h'];
  if (res.verdict === 'valid') {
    h += '<section class="panel valid"><div class="eyebrow">Valet consequentia</div><h2>The conclusion follows.</h2>'
      + '<p>There is no case in which these premises are true and the conclusion false, whatever the terms and verbs signify and whatever the names name.</p></section>';
  } else if (res.verdict === 'invalid') {
    var m = res.model, L = function (u) { return letters[u] || 'x' + u; };
    function tname(t) { return t === 0 ? (m.nTimes > 1 ? 'Now' : 'The case') : 'Time ' + (t + 1); }
    function cell(yes) { return '<td class="' + (yes ? 'yes' : 'no') + '">' + (yes ? 'yes' : 'no') + '</td>'; }
    h += '<section class="panel invalid"><div class="eyebrow">Non valet consequentia</div><h2>The conclusion does not follow.</h2><p>'
      + (m.nThings === 0 ? 'Suppose there is nothing at all.' : (m.nThings === 1 ? 'Suppose there is just one thing' : 'Suppose there are just ' + m.nThings + ' things') + ', as described below.')
      + ' Then every premise is true and the conclusion is false:</p>';
    if (p.names.length) h += '<div class="pairs">' + p.names.map(function (n) { return '<em>' + esc(n) + '</em> is ' + L(m.den[n]); }).join(' · ') + '</div>';
    for (var t = 0; t < m.nTimes && m.nThings > 0; t++) {
      h += '<div class="time"><h3>' + tname(t) + '</h3></div>';
      var all = JSON.stringify([p.prem, p.concl]), being = [];          // the senses of being the argument speaks of
      if (/"k":"ens"/.test(all)) being.push(['c', 'is']);
      if (/"s":"(realis|primarius)"/.test(all)) being.push(['e', 'real']);
      if (/"s":"primarius"/.test(all)) being.push(['s', 'subsists']);
      if (p.terms.length || being.length) {
        h += '<div class="scroll"><table><thead><tr><th scope="col">Thing</th>' + p.terms.concat(being.map(function (b) { return b[1]; })).map(function (n) { return '<th scope="col">' + esc(n) + '</th>'; }).join('') + '</tr></thead><tbody>';
        for (var u = 0; u < m.nThings; u++) h += '<tr><th scope="row">' + L(u) + '</th>' + p.terms.map(function (_, i) { return cell(m.facts['a|' + i + '|' + u + '|' + t] === true); }).join('')
          + being.map(function (b) { return cell(m.facts[b[0] + '|' + u + '|' + t] === true); }).join('') + '</tr>';
        h += '</tbody></table></div>';
      }
      p.verbs.forEach(function (v) {
        var pairs = [];
        Object.keys(m.facts).forEach(function (key) {
          var k = key.split('|');
          if (k[0] === 'r' && k[1] === v && parseInt(k[2], 10) === t && m.facts[key] === true) pairs.push(L(parseInt(k[3], 10)) + ' <em>' + esc(v) + '</em> ' + k.slice(4).map(function (n) { return L(parseInt(n, 10)); }).join(', '));
        });
        h += '<div class="pairs">' + (pairs.length ? pairs.join(' · ') : 'Nothing <em>' + esc(v) + '</em> anything.') + '</div>';
      });
    }
    h += '<div class="lines">' + p.prem.map(function (r) { return '<div><span class="tv true">True</span><span class="s">' + esc(r.text) + '.</span></div>'; }).join('')
      + '<div><span class="tv false">False</span><span class="s">' + esc(p.concl.text) + '.</span></div></div></section>';
  } else {
    h += '<section class="panel unknown"><div class="eyebrow">Non liquet</div><h2>Not decided here.</h2>'
      + '<p>With verbs, a consequence can need more things than this page will try, and no procedure settles every such case. No case against the consequence was found, but this is not a proof. The Lean statement below can settle it.</p></section>';
  }
  var note = res.verdict === 'invalid' ? 'In the Thomistica library this statement is rejected: the tactic reports an error, because no proof exists.'
    : 'Paste this into a file in the Thomistica library. If Lean accepts it, the consequence holds; the tactic finds most such proofs, not all.';
  h += '<section class="lean"><div class="leanhead"><h2>The same claim in Lean</h2><button type="button" class="btn small" data-act="copy">' + (state.copied ? 'Copied' : 'Copy') + '</button></div>'
    + '<p>' + note + '</p><pre>' + esc(TPOL.lean(p, res.verdict)) + '</pre></section>';
  document.getElementById('result').innerHTML = h;
}
function renderAll() { renderPol(); renderTerms(); renderArgument(); renderResult(); }
function changed() { state.result = null; state.copied = false; }

// ---------- events ----------
document.addEventListener('input', function (e) {
  var t = e.target;
  if (t.hasAttribute('data-term')) { state.terms[parseInt(t.getAttribute('data-term'), 10)] = t.value; changed(); renderArgument(); renderResult(); }
  if (t.hasAttribute('data-abs')) {
    var ai = parseInt(t.getAttribute('data-abs'), 10);
    state.abs[ai] = t.value;
    if (!t.value.trim()) {          // with no name for the abstract form, rows that used it fall back to the term
      var back = function (v) { var q = parseTerm(v); return q.abs && q.atom === ai ? '' + ai : v; };
      state.prem.concat([state.concl]).forEach(function (r) { r.s = back(r.s); r.p = back(r.p); r.x = back(r.x); });
    }
    changed(); renderArgument(); renderResult();
  }
});
document.addEventListener('change', function (e) {
  var t = e.target;
  if (t.hasAttribute('data-ess')) { state.ess[parseInt(t.getAttribute('data-ess'), 10)] = t.checked; changed(); renderResult(); return; }
  if (t.hasAttribute('data-simp')) { state.simp[parseInt(t.getAttribute('data-simp'), 10)] = t.checked; changed(); renderResult(); return; }
  if (t.hasAttribute('data-sing')) { state.sing[parseInt(t.getAttribute('data-sing'), 10)] = t.checked; changed(); renderResult(); return; }
  if (!t.hasAttribute('data-row')) return;
  var id = t.getAttribute('data-row'), r = id === 'c' ? state.concl : state.prem[parseInt(id, 10)];
  r[t.getAttribute('data-key')] = t.value; changed(); renderAll();
  var again = document.querySelector('[data-row="' + id + '"][data-key="' + t.getAttribute('data-key') + '"]');
  if (again) again.focus();
});
document.addEventListener('click', function (e) {
  var t = e.target.closest('[data-act]');
  if (!t) return;
  var act = t.getAttribute('data-act'), i = parseInt(t.getAttribute('data-i'), 10);
  if (act === 'lang') { state.lang = t.getAttribute('data-lang'); renderArgument(); renderResult(); return; }
  if (act === 'toform') { state.pol = null; changed(); renderAll(); return; }
  if (act === 'check') { if (state.pol) state.result = TC.check(state.pol.prem.map(function (r) { return r.ast; }), state.pol.concl.ast, { maxThings: 6 }); else runCheck(); renderResult(); document.getElementById('result').scrollIntoView({ behavior: window.matchMedia('(prefers-reduced-motion: reduce)').matches ? 'auto' : 'smooth', block: 'nearest' }); return; }
  if (act === 'copy') {
    if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(state.pol ? TPOL.lean(state.pol, state.result.verdict) : leanText(state.result.verdict)).then(function () { state.copied = true; renderResult(); }, function () {});
    return;
  }
  if (act === 'parse') {
    var txt = document.getElementById('text').value, vb = document.getElementById('verbs').value;
    var out = TP.parse(txt, vb), box = document.getElementById('parsed'), h = '';
    vb = vb.split(/[,;\n]+/).filter(function (v) { return v.indexOf('=') < 0; }).join(',');          // "whiteness = white" is not a verb
    // verbs, identity, relative clauses and the definite article go to the relational reader
    var relational = vb.trim() !== '' || /\b(the same as|identical to|idem quod|itself|himself|herself|who|which|se)\b/i.test(txt) || (/(^|[.;\n]\s*)(therefore |ergo )?the /i.test(txt) && !(out.ok && out.special));
    if (relational || !out.ok) {
      var pol = TPOL.parse(txt, vb);
      if (pol.ok) {
        state.pol = pol; state.lang = 'en'; changed();
        box.innerHTML = '<div class="okline">Read as a relational argument. Check that this is what you meant.</div>' + pol.notes.map(function (n) { return '<div>' + esc(n) + '</div>'; }).join('');
        renderAll(); return;
      }
      if (relational || out.errors.some(function (er) { return /copula/.test(er.message); })) out = pol;
    }
    state.pol = null;
    if (!out.ok) {
      h = out.errors.map(function (er) { return '<div class="err">' + (er.sentence ? '<q>' + esc(er.sentence) + '</q> — ' : '') + esc(er.message) + '</div>'; }).join('');
      box.innerHTML = h; return;
    }
    state.terms = out.terms.slice(); state.sing = out.sing.slice(); state.abs = (out.abs || []).slice(); state.ess = []; state.simp = [];
    state.prem = out.prem.map(function (r) { return R(r.form, r.s, r.p, r); });
    state.concl = R(out.concl.form, out.concl.s, out.concl.p, out.concl);
    if (/\b(omnis|omne|nullus|nullum|quidam|ergo|est|tantum)\b/i.test(document.getElementById('text').value)) state.lang = 'la'; else state.lang = 'en';
    h = '<div class="okline">Read into the form below. Check that this is what you meant.</div>'
      + out.notes.map(function (n) { return '<div>' + esc(n) + '</div>'; }).join('');
    if (out.remarks && out.remarks.length) h += '<div class="remarks"><strong>The assistant’s notes</strong><ul>' + out.remarks.map(function (n) { return '<li>' + esc(n) + '</li>'; }).join('') + '</ul></div>';
    box.innerHTML = h; changed(); renderAll();
    return;
  }
  if (act === 'prompt') {
    var prose = document.getElementById('prose').value.trim();
    if (!prose) { document.getElementById('prose').focus(); return; }
    document.getElementById('prompttext').textContent = TPROMPT.build(prose);
    document.getElementById('promptbox').hidden = false;
    document.getElementById('copyprompt').textContent = 'Copy the request';
    return;
  }
  if (act === 'copyprompt') {
    var pt = document.getElementById('prompttext').textContent;
    if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(pt).then(function () { t.textContent = 'Copied'; }, function () {});
    return;
  }
  if (act === 'addterm') { state.terms.push(''); state.sing.push(false); state.abs.push(''); state.ess.push(false); state.simp.push(false); }
  else if (act === 'rmterm') {
    var mv = function (a) { return a === i ? 0 : (a > i ? a - 1 : a); };
    var fix = function (v) {
      var p = parseTerm(v);
      if (p.ens) return v;
      if (p.abs) return p.atom === i || p.of === i ? '0' : mv(p.atom) + '^' + (p.of < 0 ? '' : mv(p.of));
      return mv(p.atom) + (p.neg ? '!' : '');
    };
    var fixRow = function (r) { return Object.assign({}, r, { s: fix(r.s), p: fix(r.p), x: fix(r.x) }); };
    state.terms.splice(i, 1); state.sing.splice(i, 1); state.abs.splice(i, 1); state.ess.splice(i, 1); state.simp.splice(i, 1); state.prem = state.prem.map(fixRow); state.concl = fixRow(state.concl);
  }
  else if (act === 'addprem') state.prem.push(R('A', '0', '1'));
  else if (act === 'rmprem') state.prem.splice(i, 1);
  else if (act === 'preset') {
    var p = PRESETS[i];
    state.pol = null; state.terms = p.terms.slice(); state.sing = (p.sing || []).slice(); state.abs = (p.abs || []).slice(); state.ess = (p.ess || []).slice(); state.simp = (p.simp || []).slice(); state.prem = p.prem.map(function (r) { return Object.assign({}, r); }); state.concl = Object.assign({}, p.concl);
  }
  changed(); renderAll();
});
document.getElementById('presets').innerHTML = PRESETS.map(function (p, i) { return '<button type="button" class="btn small" data-act="preset" data-i="' + i + '">' + esc(p.label) + '</button>'; }).join('');
renderAll();
})();
