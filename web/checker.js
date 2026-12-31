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
var TC = (function () {
  function T(s, f, t, u) { return { k: 'T', s: s, f: f, t: t, u: u }; }
  function V(s, f, t) { return { k: 'V', s: s, f: f, t: t }; }
  function F(key, val) { return { k: 'F', key: key, val: val }; }
  function alts(a) { return { k: 'alts', alts: a }; }
  function ex(sort, make) { return { k: 'ex', sort: sort, make: make }; }
  function U(sort, make) { return { k: 'U', sort: sort, make: make }; }
  function kb(t1, t2) { return 'b|' + t1 + '|' + t2; }

  function expandV(it) {
    var s = it.s, f = it.f, t = it.t;
    switch (f.k) {
      case 'E': return [V(!s, { k: 'I', s: f.s, p: f.p }, t)];
      case 'O': return [V(!s, { k: 'A', s: f.s, p: f.p }, t)];
      case 'I':
        if (s) return [ex('thing', function (u) { return [T(true, f.s, t, u), T(true, f.p, t, u)]; })];
        return [U('thing', function (u) { return [alts([[T(false, f.s, t, u)], [T(false, f.p, t, u)]])]; })];
      case 'A':
        if (s) return [ex('thing', function (u) { return [T(true, f.s, t, u)]; }),
          U('thing', function (u) { return [alts([[T(false, f.s, t, u)], [T(true, f.p, t, u)]])]; })];
        return [alts([[U('thing', function (u) { return [T(false, f.s, t, u)]; })],
          [ex('thing', function (u) { return [T(true, f.s, t, u), T(false, f.p, t, u)]; })]])];
      case 'neg': return [V(!s, f.p, t)];
      case 'et': return s ? [V(true, f.p, t), V(true, f.q, t)] : [alts([[V(false, f.p, t)], [V(false, f.q, t)]])];
      case 'vel': return s ? [alts([[V(true, f.p, t)], [V(true, f.q, t)]])] : [V(false, f.p, t), V(false, f.q, t)];
      case 'si':
        if (s) return [U('time', function (x) { return [alts([[V(false, f.p, x)], [V(true, f.q, x)]])]; })];
        return [ex('time', function (x) { return [V(true, f.p, x), V(false, f.q, x)]; })];
      case 'poss':
        if (s) return [ex('time', function (x) { return [V(true, f.p, x)]; })];
        return [U('time', function (x) { return [V(false, f.p, x)]; })];
      case 'olim':
        if (s) return [ex('time', function (x) { return [F(kb(x, t), true), V(true, f.p, x)]; })];
        return [U('time', function (x) { return [alts([[F(kb(x, t), false)], [V(false, f.p, x)]])]; })];
      case 'fut':
        if (s) return [ex('time', function (x) { return [F(kb(t, x), true), V(true, f.p, x)]; })];
        return [U('time', function (x) { return [alts([[F(kb(t, x), false)], [V(false, f.p, x)]])]; })];
    }
    throw new Error('prop ' + f.k);
  }
  function expandT(it) {
    var s = it.s, f = it.f, t = it.t, u = it.u;
    switch (f.k) {
      case 'atom': return [F('a|' + f.a + '|' + u + '|' + t, s)];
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
      later: b.later.slice(), exq: b.exq.slice(), univ: b.univ.slice(), done: b.done.slice(), owner: Object.assign({}, b.owner) };
  }
  var CLOSED = 'closed', UNKNOWN = 'unknown';

  function solve(b, lim) {
    for (;;) {
      if (++lim.steps > lim.maxSteps) return UNKNOWN;
      if (b.todo.length) {
        var it = b.todo.pop();
        if (it.k === 'F') {
          if (b.facts.hasOwnProperty(it.key)) { if (b.facts[it.key] !== it.val) return CLOSED; }
          else b.facts[it.key] = it.val;
          if (it.val && it.key.charAt(0) === 'a') {      // a singular term already true of another thing
            var kp = it.key.split('|');
            if (lim.singular[kp[1]]) {
              if (b.owner.hasOwnProperty(kp[1]) && b.owner[kp[1]] !== kp[2]) return CLOSED;
              b.owner[kp[1]] = kp[2];
            }
          }
        } else if (it.k === 'V') { Array.prototype.push.apply(b.todo, expandV(it)); }
        else if (it.k === 'T') { Array.prototype.push.apply(b.todo, expandT(it)); }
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
      if (b.later.length) {
        var a = b.later.pop(), unknown = false;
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
      case 'aliud': return !trueOf(m, f.p, t, u);
      case 'et': return trueOf(m, f.p, t, u) && trueOf(m, f.q, t, u);
      case 'vel': return trueOf(m, f.p, t, u) || trueOf(m, f.q, t, u);
      case 'poss': for (x = 0; x < m.nTimes; x++) if (trueOf(m, f.p, x, u)) return true; return false;
      case 'olim': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(x, t)) && trueOf(m, f.p, x, u)) return true; return false;
      case 'fut': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(t, x)) && trueOf(m, f.p, x, u)) return true; return false;
    }
    throw new Error('term ' + f.k);
  }
  function verum(m, f, t) {
    var u, x, some, all;
    switch (f.k) {
      case 'A': case 'O':
        some = false; all = true;
        for (u = 0; u < m.nThings; u++) if (trueOf(m, f.s, t, u)) { some = true; if (!trueOf(m, f.p, t, u)) all = false; }
        return f.k === 'A' ? (some && all) : !(some && all);
      case 'I': case 'E':
        some = false;
        for (u = 0; u < m.nThings; u++) if (trueOf(m, f.s, t, u) && trueOf(m, f.p, t, u)) some = true;
        return f.k === 'I' ? some : !some;
      case 'neg': return !verum(m, f.p, t);
      case 'et': return verum(m, f.p, t) && verum(m, f.q, t);
      case 'vel': return verum(m, f.p, t) || verum(m, f.q, t);
      case 'si': for (x = 0; x < m.nTimes; x++) if (verum(m, f.p, x) && !verum(m, f.q, x)) return false; return true;
      case 'poss': for (x = 0; x < m.nTimes; x++) if (verum(m, f.p, x)) return true; return false;
      case 'olim': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(x, t)) && verum(m, f.p, x)) return true; return false;
      case 'fut': for (x = 0; x < m.nTimes; x++) if (fact(m, kb(t, x)) && verum(m, f.p, x)) return true; return false;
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
  function refutes(m, premises, conclusion, singular) {
    if (singular && !respects(m, singular)) return false;
    for (var i = 0; i < premises.length; i++) if (!verum(m, premises[i], 0)) return false;
    return !verum(m, conclusion, 0);
  }
  // Drop a thing or a time (never the present, time 0), renumbering the rest.
  function without(m, sort, id) {
    var out = { nThings: m.nThings - (sort === 'thing' ? 1 : 0), nTimes: m.nTimes - (sort === 'time' ? 1 : 0), facts: {} };
    function re(n, isSort) { n = parseInt(n, 10); if (!isSort) return n; if (n === id) return -1; return n > id ? n - 1 : n; }
    Object.keys(m.facts).forEach(function (key) {
      var p = key.split('|'), a, b;
      if (p[0] === 'a') { a = re(p[2], sort === 'thing'); b = re(p[3], sort === 'time'); if (a >= 0 && b >= 0) out.facts['a|' + p[1] + '|' + a + '|' + b] = m.facts[key]; }
      else if (p[0] === 'c') { a = re(p[1], sort === 'thing'); b = re(p[2], sort === 'time'); if (a >= 0 && b >= 0) out.facts['c|' + a + '|' + b] = m.facts[key]; }
      else { a = re(p[1], sort === 'time'); b = re(p[2], sort === 'time'); if (a >= 0 && b >= 0) out.facts[kb(a, b)] = m.facts[key]; }
    });
    return out;
  }
  function shrink(m, premises, conclusion, singular) {
    for (var changed = true; changed;) {
      changed = false;
      for (var u = m.nThings - 1; u >= 0 && !changed; u--) { var a = without(m, 'thing', u); if (refutes(a, premises, conclusion, singular)) { m = a; changed = true; } }
      for (var t = m.nTimes - 1; t >= 1 && !changed; t--) { var b = without(m, 'time', t); if (refutes(b, premises, conclusion, singular)) { m = b; changed = true; } }
    }
    return m;
  }
  // -> { verdict: 'valid' } | { verdict: 'invalid', model } | { verdict: 'unknown' }
  function check(premises, conclusion, opts) {
    opts = opts || {};
    var singular = {};
    (opts.singular || []).forEach(function (a) { singular[a] = true; });
    var lim = { steps: 0, maxSteps: opts.maxSteps || 400000, maxThings: opts.maxThings || 5, maxTimes: opts.maxTimes || 4,
      singular: singular, hasSingular: (opts.singular || []).length > 0 };
    var b = { nThings: 0, nTimes: 1, facts: {}, todo: [], later: [], exq: [], univ: [], done: [], owner: {} };
    premises.forEach(function (p) { b.todo.push(V(true, p, 0)); });
    b.todo.push(V(false, conclusion, 0));
    var r = solve(b, lim);
    if (r === CLOSED) return { verdict: 'valid', steps: lim.steps };
    if (r === UNKNOWN) return { verdict: 'unknown', steps: lim.steps };
    if (!refutes(r, premises, conclusion, singular)) return { verdict: 'unknown', steps: lim.steps, bug: true };
    return { verdict: 'invalid', model: shrink(r, premises, conclusion, singular), steps: lim.steps };
  }
  return { check: check, verum: verum, trueOf: trueOf, respects: respects };
})();
if (typeof module !== 'undefined') module.exports = TC;
