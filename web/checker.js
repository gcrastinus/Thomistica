// A tableau decision procedure for the Thomistica semantics (Basic.lean), for terms built from
// atom, non, et, vel, olim, fut, poss, aliud and propositions A E I O neg et vel si poss olim fut.
// A closed tableau proves validity. An open, saturated branch is a countermodel, which is then
// checked by direct evaluation. If the size or step limits are reached the answer is "unknown".
//
// Some simple terms may be declared singular: true of at most one thing, at whatever time
// (Model.Singularis).  The verdict is then about every model in which they are singular, which
// is a material consequence in the library's terms.  With singular terms a new witness is no
// longer the most general choice, since it might be a thing already in view, so each choice of
// witness is tried: every thing in view, and a new thing distinct from all of them.
//
// Polyadic formulae (Polyadica.lean, after Klima's AMPL) are decided by the same tableau.  They
// are evaluated under an assignment g of things, or of the zero-entity (null), to variables:
//   { k:'pr', t, P }        P(t), with P a term as above      { k:'r', R, args:[t1,t2(,t3)] }
//   { k:'id', a, b }        a = b                             { k:'ex1', a }   E(a)
//   { k:'q', x, A, B }      (∃x.A)(B)                         { k:'iota', x, A, B }  (Ix.A)(B)
//   { k:'imp', p, q }       the material conditional; neg, et, vel, poss, olim, fut as above
// A singular term t is { c: name }, an individual parameter, or { v: n }, a variable.  Things in
// a branch are distinct, so identity is settled by comparing them, and every way in which the
// parameters may name the same or different things is tried.
//
// Abstract terms and being (Significatio.lean, Ens.lean; Klima, "Semantic Principles", and Nova
// Ars VI).  { k:'abs', a } is the abstract counterpart of the simple term a ("whiteness"): it is
// true of the actual things that a signifies in something.  { k:'absDe', a, s } is "an S's
// a-ness".  For a term with an abstract counterpart in the argument, what it signifies in each
// thing is tracked as a fact g|a|u|t|v, "a signifies v in u at t", and the term is true of u when
// that v is actual.  { k:'ens', s } is being as a predicate, in the sense s: 'rationis' (actual,
// the sense of the copula), 'realis' or 'primarius' (subsistent); each implies the one before.
// A simple term is true of a thing only if what it signifies there is actual, so wherever any
// term is true of anything, something is actual.
//
// Two assumptions may be made about a simple term (Ens.lean: Model.Essentialis,
// Model.TerminusSimplex).  Essential: a thing the term is ever true of is, whenever it is a real
// being, such that the term is true of it and what the term signifies in it is real.  Simple: in
// a thing it is ever true of the term signifies that very thing, which is real exactly when it
// is at all.  These are all that the two conditions come to in the language of terms, save where
// a simple thing shares a form with another thing under an essential term; a case of that kind
// is not trusted, and the answer is then "unknown".
var TC = (function () {
  function T(s, f, t, u) { return { k: 'T', s: s, f: f, t: t, u: u }; }
  function V(s, f, t, g) { return { k: 'V', s: s, f: f, t: t, g: g || null }; }
  function F(key, val) { return { k: 'F', key: key, val: val }; }
  function alts(a) { return { k: 'alts', alts: a }; }
  function ex(sort, make) { return { k: 'ex', sort: sort, make: make }; }
  function U(sort, make) { return { k: 'U', sort: sort, make: make }; }
  function kb(t1, t2) { return 'b|' + t1 + '|' + t2; }
  function contra() { return [F('#', true), F('#', false)]; }
  function val(g, term, den) {
    if (term.hasOwnProperty('c')) return den[term.c];
    return g && g.hasOwnProperty(term.v) && g[term.v] !== null ? g[term.v] : null;
  }
  function put(g, x, u) { var n = Object.assign({}, g || {}); n[x] = u; return n; }
  function kr(R, t, us) { return 'r|' + R + '|' + t + '|' + us.join('|'); }

  function expandV(it, den) {
    var s = it.s, f = it.f, t = it.t, g = it.g, us, u, i;
    function W(s2, f2, t2, g2) { return V(s2, f2, t2, g2 === undefined ? g : g2); }
    switch (f.k) {
      case 'E': return [W(!s, { k: 'I', s: f.s, p: f.p }, t)];
      case 'O': return [W(!s, { k: 'A', s: f.s, p: f.p }, t)];
      case 'I':
        if (s) return [ex('thing', function (u) { return [T(true, f.s, t, u), T(true, f.p, t, u)]; })];
        return [U('thing', function (u) { return [alts([[T(false, f.s, t, u)], [T(false, f.p, t, u)]])]; })];
      case 'A':
        if (s) return [ex('thing', function (u) { return [T(true, f.s, t, u)]; }),
          U('thing', function (u) { return [alts([[T(false, f.s, t, u)], [T(true, f.p, t, u)]])]; })];
        return [alts([[U('thing', function (u) { return [T(false, f.s, t, u)]; })],
          [ex('thing', function (u) { return [T(true, f.s, t, u), T(false, f.p, t, u)]; })]])];
      case 'neg': return [W(!s, f.p, t)];
      case 'et': return s ? [W(true, f.p, t), W(true, f.q, t)] : [alts([[W(false, f.p, t)], [W(false, f.q, t)]])];
      case 'vel': return s ? [alts([[W(true, f.p, t)], [W(true, f.q, t)]])] : [W(false, f.p, t), W(false, f.q, t)];
      case 'si':
        if (s) return [U('time', function (x) { return [alts([[W(false, f.p, x)], [W(true, f.q, x)]])]; })];
        return [ex('time', function (x) { return [W(true, f.p, x), W(false, f.q, x)]; })];
      case 'poss':
        if (s) return [ex('time', function (x) { return [W(true, f.p, x)]; })];
        return [U('time', function (x) { return [W(false, f.p, x)]; })];
      case 'olim':
        if (s) return [ex('time', function (x) { return [F(kb(x, t), true), W(true, f.p, x)]; })];
        return [U('time', function (x) { return [alts([[F(kb(x, t), false)], [W(false, f.p, x)]])]; })];
      case 'fut':
        if (s) return [ex('time', function (x) { return [F(kb(t, x), true), W(true, f.p, x)]; })];
        return [U('time', function (x) { return [alts([[F(kb(t, x), false)], [W(false, f.p, x)]])]; })];
      case 'imp': return s ? [alts([[W(false, f.p, t)], [W(true, f.q, t)]])] : [W(true, f.p, t), W(false, f.q, t)];
      case 'pr':
        u = val(g, f.t, den);
        if (u === null) return s ? contra() : [];
        return [T(s, f.P, t, u)];
      case 'r':
        us = f.args.map(function (a) { return val(g, a, den); });
        for (i = 0; i < us.length; i++) if (us[i] === null) return s ? contra() : [];
        return [F(kr(f.R, t, us), s)];
      case 'id':
        us = [val(g, f.a, den), val(g, f.b, den)];
        return ((us[0] !== null && us[0] === us[1]) === s) ? [] : contra();
      case 'ex1':
        u = val(g, f.a, den);
        if (u === null) return s ? contra() : [];
        return [F('c|' + u + '|' + t, s)];
      case 'q':
        if (s) return [alts([
          [ex('thing', function (w) { return [W(true, f.A, t, put(g, f.x, w)), W(true, f.B, t, put(g, f.x, w))]; })],
          [U('thing', function (w) { return [W(false, f.A, t, put(g, f.x, w))]; }), W(true, f.B, t, put(g, f.x, null))]])];
        return [U('thing', function (w) { return [alts([[W(false, f.A, t, put(g, f.x, w))], [W(false, f.B, t, put(g, f.x, w))]])]; }),
          alts([[ex('thing', function (w) { return [W(true, f.A, t, put(g, f.x, w))]; })], [W(false, f.B, t, put(g, f.x, null))]])];
      case 'iota':
        if (s) return [alts([
          [ex('thing', function (w) { return [W(true, f.A, t, put(g, f.x, w)), W(true, f.B, t, put(g, f.x, w)),
            U('thing', function (o) { return o === w ? [] : [alts([[W(false, f.A, t, put(g, f.x, o))], [W(false, f.B, t, put(g, f.x, o))]])]; })]; })],
          [U('thing', function (w) { return [W(false, f.A, t, put(g, f.x, w))]; }), W(true, f.B, t, put(g, f.x, null))]])];
        return [U('thing', function (w) { return [alts([[W(false, f.A, t, put(g, f.x, w))], [W(false, f.B, t, put(g, f.x, w))],
            [ex('thing', function (o) { return o === w ? contra() : [W(true, f.A, t, put(g, f.x, o)), W(true, f.B, t, put(g, f.x, o))]; })]])]; }),
          alts([[ex('thing', function (w) { return [W(true, f.A, t, put(g, f.x, w))]; })], [W(false, f.B, t, put(g, f.x, null))]])];
    }
    throw new Error('prop ' + f.k);
  }
  function expandT(it, b, lim) {
    var s = it.s, f = it.f, t = it.t, u = it.u, key, ck = 'c|' + u + '|' + t;
    switch (f.k) {
      case 'atom':
        if (!lim.forms[f.a]) return [F('a|' + f.a + '|' + u + '|' + t, s)];
        key = 'g|' + f.a + '|' + u + '|' + t;
        if (!s) return [F('a|' + f.a + '|' + u + '|' + t, false),
          U('thing', function (v) { return [alts([[F(key + '|' + v, false)], [F('c|' + v + '|' + t, false)]])]; })];
        if (b.sgv.hasOwnProperty(key)) return [F('a|' + f.a + '|' + u + '|' + t, true), F('c|' + b.sgv[key] + '|' + t, true)];
        return [F('a|' + f.a + '|' + u + '|' + t, true),
          ex('thing', function (v) { return [F(key + '|' + v, true), F('c|' + v + '|' + t, true)]; })];
      case 'abs':
        if (s) return [F(ck, true), ex('thing', function (w) { return [F('g|' + f.a + '|' + w + '|' + t + '|' + u, true)]; })];
        return [alts([[F(ck, false)], [U('thing', function (w) { return [F('g|' + f.a + '|' + w + '|' + t + '|' + u, false)]; })]])];
      case 'absDe':
        if (s) return [F(ck, true), ex('thing', function (w) { return [T(true, f.s, t, w), F('g|' + f.a + '|' + w + '|' + t + '|' + u, true)]; })];
        return [alts([[F(ck, false)], [U('thing', function (w) { return [alts([[T(false, f.s, t, w)], [F('g|' + f.a + '|' + w + '|' + t + '|' + u, false)]])]; })]])];
      case 'ens': return [F(({ primarius: 's|', realis: 'e|', rationis: 'c|' })[f.s] + u + '|' + t, s)];
      case 'non':
        if (s) return [F('c|' + u + '|' + t, true), T(false, f.p, t, u)];
        return [alts([[F('c|' + u + '|' + t, false)], [T(true, f.p, t, u)]])];
      case 'aliud': return [T(!s, f.p, t, u)];
      case 'et': return s ? [T(true, f.p, t, u), T(true, f.q, t, u)] : [alts([[T(false, f.p, t, u)], [T(false, f.q, t, u)]])];
      case 'vel': return s ? [alts([[T(true, f.p, t, u)], [T(true, f.q, t, u)]])] : [T(false, f.p, t, u), T(false, f.q, t, u)];
      case 'poss':
        if (s) return [ex('time', function (x) { return [T(true, f.p, x, u)]; })];
        return [U('time', function (x) { return [T(false, f.p, x, u)]; })];
      case 'olim':
        if (s) return [ex('time', function (x) { return [F(kb(x, t), true), T(true, f.p, x, u)]; })];
        return [U('time', function (x) { return [alts([[F(kb(x, t), false)], [T(false, f.p, x, u)]])]; })];
      case 'fut':
        if (s) return [ex('time', function (x) { return [F(kb(t, x), true), T(true, f.p, x, u)]; })];
        return [U('time', function (x) { return [alts([[F(kb(t, x), false)], [T(false, f.p, x, u)]])]; })];
    }
    throw new Error('term ' + f.k);
  }

  function clone(b) {
    return { nThings: b.nThings, nTimes: b.nTimes, facts: Object.assign({}, b.facts), todo: b.todo.slice(),
      later: b.later.slice(), exq: b.exq.slice(), univ: b.univ.slice(), done: b.done.slice(), owner: Object.assign({}, b.owner),
      sgv: Object.assign({}, b.sgv), need: Object.assign({}, b.need) };
  }
  var CLOSED = 'closed', UNKNOWN = 'unknown';

  // How a list of items stands against the facts of a branch, without branching: 'no' if it
  // contradicts them, 'yes' if it already holds, 'open' otherwise.
  function settle(items, b, lim) {
    var stack = items.slice(), fs = {}, open = false, it, j, st, any, all;
    while (stack.length) {
      it = stack.pop(); lim.steps++;
      if (it.k === 'F') {
        if (b.facts.hasOwnProperty(it.key)) { if (b.facts[it.key] !== it.val) return 'no'; }
        else open = true;
        if (fs.hasOwnProperty(it.key) && fs[it.key] !== it.val) return 'no';
        fs[it.key] = it.val;
      } else if (it.k === 'V') Array.prototype.push.apply(stack, expandV(it, lim.den));
      else if (it.k === 'T') Array.prototype.push.apply(stack, expandT(it, b, lim));
      else if (it.k === 'alts') {
        any = false; all = true;
        for (j = 0; j < it.alts.length; j++) {
          st = settle(it.alts[j], b, lim);
          if (st === 'yes') any = true;
          if (st !== 'no') all = false;
        }
        if (all) return 'no';
        if (!any) open = true;
      } else open = true;
    }
    return open ? 'open' : 'yes';
  }

  function solve(b, lim) {
    for (;;) {
      if (++lim.steps > lim.maxSteps) return UNKNOWN;
      if (b.todo.length) {
        var it = b.todo.pop();
        if (it.k === 'F') {
          if (b.facts.hasOwnProperty(it.key)) { if (b.facts[it.key] !== it.val) return CLOSED; }
          else {
            b.facts[it.key] = it.val;
            var c0 = it.key.charAt(0), rest = it.key.slice(2), gp;
            if (it.val && c0 === 's') b.todo.push(F('e|' + rest, true));            // what subsists is real
            else if (it.val && c0 === 'e') b.todo.push(F('c|' + rest, true));       // what is real is actual
            else if (!it.val && c0 === 'c') b.todo.push(F('e|' + rest, false));
            else if (!it.val && c0 === 'e') b.todo.push(F('s|' + rest, false));
            else if (it.val && c0 === 'g') {                                        // a term signifies one thing in a thing
              gp = it.key.split('|'); rest = gp.slice(0, 4).join('|');
              if (b.sgv.hasOwnProperty(rest) && b.sgv[rest] !== +gp[4]) return CLOSED;
              b.sgv[rest] = +gp[4];
            }
            else if (it.val && c0 === 'a' && !lim.forms[it.key.split('|')[1]]) b.need[it.key.split('|')[3]] = true;
          }
          if (it.val && it.key.charAt(0) === 'a') {      // a singular term already true of another thing
            var kp = it.key.split('|');
            if (lim.singular[kp[1]]) {
              if (b.owner.hasOwnProperty(kp[1]) && b.owner[kp[1]] !== kp[2]) return CLOSED;
              b.owner[kp[1]] = kp[2];
            }
          }
        } else if (it.k === 'V') { Array.prototype.push.apply(b.todo, expandV(it, lim.den)); }
        else if (it.k === 'T') { Array.prototype.push.apply(b.todo, expandT(it, b, lim)); }
        else if (it.k === 'U') { b.univ.push(it); b.done.push(0); }
        else if (it.k === 'alts') { b.later.push(it); }
        else if (it.k === 'ex') { b.exq.push(it); }
        continue;
      }
      var progressed = false;
      for (var i = 0; i < b.univ.length; i++) {
        var n = b.univ[i].sort === 'thing' ? b.nThings : b.nTimes;
        while (b.done[i] < n) { Array.prototype.push.apply(b.todo, b.univ[i].make(b.done[i])); b.done[i]++; progressed = true; }
      }
      if (progressed) continue;
      // settle what is forced before branching: drop choices already made, take the only one left
      var forced = false, keep = [], li, lj, la, live, sat, st2;
      for (li = 0; li < b.later.length; li++) {
        la = b.later[li]; live = []; sat = false;
        for (lj = 0; lj < la.alts.length && !sat; lj++) {
          st2 = settle(la.alts[lj], b, lim);
          if (st2 === 'yes') sat = true; else if (st2 === 'open') live.push(la.alts[lj]);
        }
        if (sat) continue;
        if (live.length === 0) return CLOSED;
        if (live.length === 1) { Array.prototype.push.apply(b.todo, live[0]); forced = true; }
        else keep.push(live.length === la.alts.length ? la : alts(live));
      }
      b.later = keep;
      if (forced) continue;
      if (b.later.length) {
        var best = 0;
        for (li = 1; li < b.later.length; li++) if (b.later[li].alts.length < b.later[best].alts.length) best = li;
        var a = b.later.splice(best, 1)[0], unknown = false;
        for (var j = 0; j < a.alts.length; j++) {
          var nb = clone(b); Array.prototype.push.apply(nb.todo, a.alts[j]);
          var r = solve(nb, lim);
          if (r === UNKNOWN) unknown = true; else if (r !== CLOSED) return r;
        }
        return unknown ? UNKNOWN : CLOSED;
      }
      if (b.exq.length) {
        var e = b.exq.shift(), isThing = e.sort === 'thing';
        var count = isThing ? b.nThings : b.nTimes, cap = isThing ? lim.maxThings : lim.maxTimes;
        if (isThing && lim.hasSingular) {
          var open = count >= cap;               // at the cap the new-thing case goes unexplored
          for (var w = count; w >= 0; w--) {
            if (w === count && count >= cap) continue;
            var wb = clone(b);
            if (w === count) wb.nThings++;
            Array.prototype.push.apply(wb.todo, e.make(w));
            var wr = solve(wb, lim);
            if (wr === UNKNOWN) open = true; else if (wr !== CLOSED) return wr;
          }
          return open ? UNKNOWN : CLOSED;
        }
        if (count < cap) {
          var fb = clone(b);
          if (isThing) fb.nThings++; else fb.nTimes++;
          Array.prototype.push.apply(fb.todo, e.make(count));
          var fr = solve(fb, lim);
          if (fr !== UNKNOWN) return fr;      // a fresh witness is the most general: closed means closed
        }
        for (var o = 0; o < count; o++) {       // otherwise look for a finite case by reusing a witness
          var rb = clone(b); Array.prototype.push.apply(rb.todo, e.make(o));
          var rr = solve(rb, lim);
          if (rr !== UNKNOWN && rr !== CLOSED) return rr;
        }
        return UNKNOWN;
      }
      // where a term is true of something, what it signifies there is actual: something is actual then
      var lacking = null, nt, nu, free;
      for (nt in b.need) {
        free = -1;
        for (nu = 0; nu < b.nThings; nu++) {
          if (b.facts['c|' + nu + '|' + nt] === true) { free = -2; break; }
          if (free === -1 && !b.facts.hasOwnProperty('c|' + nu + '|' + nt)) free = nu;
        }
        if (free !== -2) { lacking = [nt, free]; break; }
      }
      if (lacking) {
        if (lacking[1] < 0) { if (b.nThings >= lim.maxThings) return UNKNOWN; lacking[1] = b.nThings++; }
        b.todo.push(F('c|' + lacking[1] + '|' + lacking[0], true));
        continue;
      }
      return { nThings: b.nThings, nTimes: b.nTimes, facts: b.facts };
    }
  }

  // Direct evaluation, clause by clause as in Model.TrueOf and Model.Verum.
  function fact(m, key) { return m.facts[key] === true; }
  function trueOf(m, f, t, u) {
    var x;
    switch (f.k) {
      case 'atom': return fact(m, 'a|' + f.a + '|' + u + '|' + t);
      case 'non': return fact(m, 'c|' + u + '|' + t) && !trueOf(m, f.p, t, u);
      case 'abs':
        if (!fact(m, 'c|' + u + '|' + t)) return false;
        for (x = 0; x < m.nThings; x++) if (fact(m, 'g|' + f.a + '|' + x + '|' + t + '|' + u)) return true;
        return false;
      case 'absDe':
        if (!fact(m, 'c|' + u + '|' + t)) return false;
        for (x = 0; x < m.nThings; x++) if (fact(m, 'g|' + f.a + '|' + x + '|' + t + '|' + u) && trueOf(m, f.s, t, x)) return true;
        return false;
      case 'ens': return fact(m, ({ primarius: 's|', realis: 'e|', rationis: 'c|' })[f.s] + u + '|' + t);
      case 'aliud': return !trueOf(m, f.p, t, u);
      case 'et': return trueOf(m, f.p, t, u) && trueOf(m, f.q, t, u);
      case 'vel': return trueOf(m, f.p, t, u) || trueOf(m, f.q, t, u);
      case 'poss': for (x = 0; x < m.nTimes; x++) if (trueOf(m, f.p, x, u)) return true; return false;
      case 'olim': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(x, t)) && trueOf(m, f.p, x, u)) return true; return false;
      case 'fut': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(t, x)) && trueOf(m, f.p, x, u)) return true; return false;
    }
    throw new Error('term ' + f.k);
  }
  function verum(m, f, t, g) {
    var u, x, some, all, us, den = m.den || {}, n;
    g = g || null;
    switch (f.k) {
      case 'A': case 'O':
        some = false; all = true;
        for (u = 0; u < m.nThings; u++) if (trueOf(m, f.s, t, u)) { some = true; if (!trueOf(m, f.p, t, u)) all = false; }
        return f.k === 'A' ? (some && all) : !(some && all);
      case 'I': case 'E':
        some = false;
        for (u = 0; u < m.nThings; u++) if (trueOf(m, f.s, t, u) && trueOf(m, f.p, t, u)) some = true;
        return f.k === 'I' ? some : !some;
      case 'neg': return !verum(m, f.p, t, g);
      case 'et': return verum(m, f.p, t, g) && verum(m, f.q, t, g);
      case 'vel': return verum(m, f.p, t, g) || verum(m, f.q, t, g);
      case 'imp': return !verum(m, f.p, t, g) || verum(m, f.q, t, g);
      case 'si': for (x = 0; x < m.nTimes; x++) if (verum(m, f.p, x, g) && !verum(m, f.q, x, g)) return false; return true;
      case 'poss': for (x = 0; x < m.nTimes; x++) if (verum(m, f.p, x, g)) return true; return false;
      case 'olim': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(x, t)) && verum(m, f.p, x, g)) return true; return false;
      case 'fut': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(t, x)) && verum(m, f.p, x, g)) return true; return false;
      case 'pr': u = val(g, f.t, den); return u !== null && trueOf(m, f.P, t, u);
      case 'r':
        us = f.args.map(function (a) { return val(g, a, den); });
        for (x = 0; x < us.length; x++) if (us[x] === null) return false;
        return fact(m, kr(f.R, t, us));
      case 'id': us = [val(g, f.a, den), val(g, f.b, den)]; return us[0] !== null && us[0] === us[1];
      case 'ex1': u = val(g, f.a, den); return u !== null && fact(m, 'c|' + u + '|' + t);
      case 'q': case 'iota':
        some = false; n = 0;
        for (u = 0; u < m.nThings; u++) if (verum(m, f.A, t, put(g, f.x, u))) { some = true; if (verum(m, f.B, t, put(g, f.x, u))) n++; }
        if (!some) return verum(m, f.B, t, put(g, f.x, null));
        return f.k === 'q' ? n > 0 : n === 1;
    }
    throw new Error('prop ' + f.k);
  }
  function respects(m, singular) {
    var owner = {};
    for (var key in m.facts) if (m.facts[key] === true && key.charAt(0) === 'a') {
      var p = key.split('|');
      if (!singular[p[1]]) continue;
      if (owner.hasOwnProperty(p[1]) && owner[p[1]] !== p[2]) return false;
      owner[p[1]] = p[2];
    }
    return true;
  }
  // For a term with an abstract counterpart, its truth of a thing follows from what it signifies.
  function normalise(m) {
    var forms = m.forms || {}, key, p;
    for (key in m.facts) if (key.charAt(0) === 'a' && forms[key.split('|')[1]]) delete m.facts[key];
    for (key in m.facts) if (key.charAt(0) === 'g' && m.facts[key] === true) {
      p = key.split('|');
      if (m.facts['c|' + p[4] + '|' + p[3]] === true) m.facts['a|' + p[1] + '|' + p[2] + '|' + p[3]] = true;
    }
    return m;
  }
  // Is this a model at all: one significate at most, the senses of being in order, and
  // something actual wherever a term is true of anything.
  function sound(m) {
    var seen = {}, key, p, k, u, ok;
    for (key in m.facts) if (m.facts[key] === true) {
      p = key.split('|');
      if (p[0] === 'g') { k = p.slice(0, 4).join('|'); if (seen.hasOwnProperty(k) && seen[k] !== p[4]) return false; seen[k] = p[4]; }
      else if (p[0] === 's' && m.facts['e|' + p[1] + '|' + p[2]] !== true) return false;
      else if (p[0] === 'e' && m.facts['c|' + p[1] + '|' + p[2]] !== true) return false;
      else if (p[0] === 'a') {
        for (ok = false, u = 0; u < m.nThings; u++) if (m.facts['c|' + u + '|' + p[3]] === true) ok = true;
        if (!ok) return false;
      }
    }
    return true;
  }
  // Does the model satisfy the assumptions?  true, false, or 'unsure' (see the note at the top).
  function assumed(m, asm) {
    var ever = {}, simpleThing = {}, forms = m.forms || {}, a, u, t, v, ok, i, key, p;
    function was(a, u) {
      var k = a + '|' + u, x;
      if (!ever.hasOwnProperty(k)) { ever[k] = false; for (x = 0; x < m.nTimes; x++) if (trueOf(m, { k: 'atom', a: a }, x, u)) ever[k] = true; }
      return ever[k];
    }
    for (i = 0; i < asm.ess.length; i++) for (a = asm.ess[i], u = 0; u < m.nThings; u++) if (was(a, u)) for (t = 0; t < m.nTimes; t++) {
      if (!fact(m, 'e|' + u + '|' + t)) continue;
      if (!trueOf(m, { k: 'atom', a: a }, t, u)) return false;
      if (forms[a]) { for (ok = false, v = 0; v < m.nThings; v++) if (fact(m, 'g|' + a + '|' + u + '|' + t + '|' + v) && fact(m, 'e|' + v + '|' + t)) ok = true; if (!ok) return false; }
    }
    for (i = 0; i < asm.simp.length; i++) for (a = asm.simp[i], u = 0; u < m.nThings; u++) if (was(a, u)) for (simpleThing[u] = true, t = 0; t < m.nTimes; t++) {
      if (fact(m, 'c|' + u + '|' + t) !== fact(m, 'e|' + u + '|' + t)) return false;
      if (trueOf(m, { k: 'atom', a: a }, t, u) !== fact(m, 'c|' + u + '|' + t)) return false;
      if (forms[a] && !fact(m, 'g|' + a + '|' + u + '|' + t + '|' + u)) return false;
    }
    if (asm.simp.length && asm.ess.length) for (key in m.facts) if (m.facts[key] === true && key.charAt(0) === 'g') {
      p = key.split('|');
      if (asm.ess.indexOf(+p[1]) >= 0 && p[2] !== p[4] && (simpleThing[p[2]] || simpleThing[p[4]])) return 'unsure';
    }
    return true;
  }
  function refutes(m, premises, conclusion, singular, asm) {
    if (!sound(m)) return false;
    if (asm && assumed(m, asm) !== true) return false;
    if (singular && !respects(m, singular)) return false;
    for (var i = 0; i < premises.length; i++) if (!verum(m, premises[i], 0)) return false;
    return !verum(m, conclusion, 0);
  }
  // Drop a thing or a time (never the present, time 0), renumbering the rest.
  function without(m, sort, id) {
    var out = { nThings: m.nThings - (sort === 'thing' ? 1 : 0), nTimes: m.nTimes - (sort === 'time' ? 1 : 0), facts: {}, den: {}, forms: m.forms }, c;
    for (c in (m.den || {})) { if (sort === 'thing' && m.den[c] === id) return null; out.den[c] = sort === 'thing' && m.den[c] > id ? m.den[c] - 1 : m.den[c]; }
    function re(n, isSort) { n = parseInt(n, 10); if (!isSort) return n; if (n === id) return -1; return n > id ? n - 1 : n; }
    Object.keys(m.facts).forEach(function (key) {
      var p = key.split('|'), a, b;
      if (p[0] === 'a') { a = re(p[2], sort === 'thing'); b = re(p[3], sort === 'time'); if (a >= 0 && b >= 0) out.facts['a|' + p[1] + '|' + a + '|' + b] = m.facts[key]; }
      else if (p[0] === 'c' || p[0] === 'e' || p[0] === 's') { a = re(p[1], sort === 'thing'); b = re(p[2], sort === 'time'); if (a >= 0 && b >= 0) out.facts[p[0] + '|' + a + '|' + b] = m.facts[key]; }
      else if (p[0] === 'g') {
        a = re(p[2], sort === 'thing'); b = re(p[3], sort === 'time'); c = re(p[4], sort === 'thing');
        if (a >= 0 && b >= 0 && c >= 0) out.facts['g|' + p[1] + '|' + a + '|' + b + '|' + c] = m.facts[key];
      }
      else if (p[0] === 'r') {
        b = re(p[2], sort === 'time'); a = p.slice(3).map(function (n) { return re(n, sort === 'thing'); });
        if (b >= 0 && a.indexOf(-1) < 0) out.facts[kr(p[1], b, a)] = m.facts[key];
      }
      else if (p[0] === 'b') { a = re(p[1], sort === 'time'); b = re(p[2], sort === 'time'); if (a >= 0 && b >= 0) out.facts[kb(a, b)] = m.facts[key]; }
    });
    return normalise(out);
  }
  function shrink(m, premises, conclusion, singular, asm) {
    for (var changed = true; changed;) {
      changed = false;
      for (var u = m.nThings - 1; u >= 0 && !changed; u--) { var a = without(m, 'thing', u); if (a && refutes(a, premises, conclusion, singular, asm)) { m = a; changed = true; } }
      for (var t = m.nTimes - 1; t >= 1 && !changed; t--) { var b = without(m, 'time', t); if (refutes(b, premises, conclusion, singular, asm)) { m = b; changed = true; } }
    }
    return m;
  }
  // -> { verdict: 'valid' } | { verdict: 'invalid', model } | { verdict: 'unknown' }
  function check(premises, conclusion, opts) {
    opts = opts || {};
    var singular = {};
    (opts.singular || []).forEach(function (a) { singular[a] = true; });
    var lim = { steps: 0, maxSteps: opts.maxSteps || 400000, maxThings: opts.maxThings || 5, maxTimes: opts.maxTimes || 4,
      singular: singular, hasSingular: (opts.singular || []).length > 0, forms: {} };
    // the individual parameters, and whether identity is in play
    var names = [], ident = false;
    (function walk(f) {
      if (!f || typeof f !== 'object') return;
      // x = x only says that x is a thing, and does not compare two things
      if (f.k === 'iota' || (f.k === 'id' && JSON.stringify(f.a) !== JSON.stringify(f.b))) ident = true;
      if (f.hasOwnProperty('c') && names.indexOf(f.c) < 0) names.push(f.c);
      if (f.k === 'abs' || f.k === 'absDe') { lim.forms[f.a] = true; lim.hasSingular = true; }   // a significate may be a thing in view
      for (var key in f) if (f[key] && typeof f[key] === 'object') walk(f[key]);
    })([premises, conclusion]);
    if (ident) lim.hasSingular = true;
    var asm = { ess: opts.essential || [], simp: opts.simple || [] }, rules = [];
    function atomT(sign, a, t, u) { return T(sign, { k: 'atom', a: a }, t, u); }
    function ever(a, make) {          // for each thing u and times t', t: a is not true of u at t', or make(u, t)
      return U('thing', function (u) { return [U('time', function (t1) { return [U('time', function (t) {
        return [alts([[atomT(false, a, t1, u)]].concat(make(u, t)))]; })]; })]; });
    }
    asm.ess.forEach(function (a) {
      rules.push(ever(a, function (u, t) {
        var holds = lim.forms[a]
          ? [atomT(true, a, t, u), ex('thing', function (v) { return [F('g|' + a + '|' + u + '|' + t + '|' + v, true), F('e|' + v + '|' + t, true)]; })]
          : [atomT(true, a, t, u)];
        return [[F('e|' + u + '|' + t, false)], holds];
      }));
    });
    asm.simp.forEach(function (a) {
      rules.push(ever(a, function (u, t) {
        var own = lim.forms[a] ? [F('g|' + a + '|' + u + '|' + t + '|' + u, true)] : [];
        return [own.concat([F('c|' + u + '|' + t, false), atomT(false, a, t, u)]),
          own.concat([F('e|' + u + '|' + t, true), atomT(true, a, t, u)])];
      }));
    });
    var unknown = false, found = null;
    // every way the parameters may name the same or different things
    (function assign(i, den, used) {
      if (found) return;
      if (i === names.length) {
        var b = { nThings: used, nTimes: 1, facts: {}, todo: [], later: [], exq: [], univ: [], done: [], owner: {}, sgv: {}, need: {} };
        lim.den = den;
        premises.forEach(function (p) { b.todo.push(V(true, p, 0)); });
        b.todo.push(V(false, conclusion, 0));
        Array.prototype.push.apply(b.todo, rules);
        var r = solve(b, lim);
        if (r === UNKNOWN) unknown = true;
        else if (r !== CLOSED) { r.den = Object.assign({}, den); r.forms = lim.forms; found = normalise(r); }
        return;
      }
      for (var w = 0; w <= used && w < lim.maxThings; w++) {
        var d = Object.assign({}, den); d[names[i]] = w;
        assign(i + 1, d, Math.max(used, w + 1));
      }
    })(0, {}, 0);
    if (!found) return { verdict: unknown ? 'unknown' : 'valid', steps: lim.steps };
    if (assumed(found, asm) === 'unsure') return { verdict: 'unknown', steps: lim.steps };
    if (!refutes(found, premises, conclusion, singular, asm)) return { verdict: 'unknown', steps: lim.steps, bug: true };
    return { verdict: 'invalid', model: shrink(found, premises, conclusion, singular, asm), steps: lim.steps };
  }
  return { check: check, verum: verum, trueOf: trueOf, respects: respects, sound: sound };
})();
if (typeof module !== 'undefined') module.exports = TC;
