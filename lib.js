(function (root, factory) {
  var api = factory();
  if (typeof module === 'object' && module.exports) module.exports = api;
  root.LPLib = api;
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  function fin(x) { return typeof x === 'number' && isFinite(x); }
  var TOL = 1e-9;

  // Read one side of a constraint such as "2x + 3y - 4" into {a, b, c} meaning a x + b y + c.
  function parseExpr(text) {
    var s = String(text).replace(/−/g, '-').replace(/\s+/g, '').replace(/\*/g, '');
    if (s === '') return null;
    var parts = s.replace(/-/g, '+-').split('+');
    var a = 0, b = 0, c = 0, seen = 0;
    for (var i = 0; i < parts.length; i++) {
      var p = parts[i];
      if (p === '') continue;
      seen++;
      var v, coef;
      if (/x$/i.test(p)) {
        v = p.slice(0, -1);
        if (v === '' || v === '+') v = '1';
        if (v === '-') v = '-1';
        coef = Number(v);
        if (!fin(coef)) return null;
        a += coef;
      } else if (/y$/i.test(p)) {
        v = p.slice(0, -1);
        if (v === '' || v === '+') v = '1';
        if (v === '-') v = '-1';
        coef = Number(v);
        if (!fin(coef)) return null;
        b += coef;
      } else {
        coef = Number(p);
        if (!fin(coef)) return null;
        c += coef;
      }
    }
    if (!seen) return null;
    return { a: a, b: b, c: c };
  }

  // "2x + 3y <= 12" -> {a:2, b:3, c:12, op:'<='}
  function parseConstraint(line) {
    var s = String(line).replace(/−/g, '-').trim();
    if (s === '') return { ok: false, reason: 'empty line' };
    var m = s.match(/^(.*?)(<=|>=|≤|≥|=|<|>)(.*)$/);
    if (!m) return { ok: false, reason: 'no <=, >= or = sign in "' + s + '"' };
    var op = m[2];
    if (op === '≤') op = '<=';
    if (op === '≥') op = '>=';
    if (op === '<') op = '<=';
    if (op === '>') op = '>=';
    var L = parseExpr(m[1]), R = parseExpr(m[3]);
    if (!L || !R) return { ok: false, reason: 'cannot read "' + s + '"' };
    return { ok: true, a: L.a - R.a, b: L.b - R.b, c: R.c - L.c, op: op, text: s };
  }

  function parseAll(text) {
    var lines = String(text).split(/\n|;/), out = [], bad = [];
    for (var i = 0; i < lines.length; i++) {
      if (String(lines[i]).trim() === '') continue;
      var p = parseConstraint(lines[i]);
      if (!p.ok) bad.push(p.reason); else out.push(p);
    }
    return { constraints: out, bad: bad };
  }

  // Turn constraints into rows of the form a x + b y <= c.
  function toRows(constraints, nonneg) {
    var rows = [];
    for (var i = 0; i < constraints.length; i++) {
      var k = constraints[i];
      if (k.op === '<=') rows.push({ a: k.a, b: k.b, c: k.c, src: k.text });
      else if (k.op === '>=') rows.push({ a: -k.a, b: -k.b, c: -k.c, src: k.text });
      else {
        rows.push({ a: k.a, b: k.b, c: k.c, src: k.text });
        rows.push({ a: -k.a, b: -k.b, c: -k.c, src: k.text });
      }
    }
    if (nonneg) {
      rows.push({ a: -1, b: 0, c: 0, src: 'x ≥ 0' });
      rows.push({ a: 0, b: -1, c: 0, src: 'y ≥ 0' });
    }
    return rows;
  }

  function holds(row, x, y) {
    return row.a * x + row.b * y <= row.c + TOL * Math.max(1, Math.abs(row.c));
  }

  // Exact feasibility for two variables by Fourier–Motzkin elimination of y.
  function feasible(rows) {
    var lows = [], ups = [], onX = [], i, j;
    for (i = 0; i < rows.length; i++) {
      var r = rows[i];
      if (Math.abs(r.b) < 1e-12) { if (Math.abs(r.a) >= 1e-12) onX.push(r); continue; }
      if (r.b > 0) ups.push(r); else lows.push(r);
    }
    // every lower bound must be at or below every upper bound, as a linear condition in x
    for (i = 0; i < lows.length; i++) {
      for (j = 0; j < ups.length; j++) {
        var lo = lows[i], up = ups[j];
        // lo: a1 x + b1 y <= c1 with b1 < 0  ->  y >= (c1 - a1 x)/b1
        // up: a2 x + b2 y <= c2 with b2 > 0  ->  y <= (c2 - a2 x)/b2
        // need (c1 - a1 x)/b1 <= (c2 - a2 x)/b2  (b1 < 0, b2 > 0: multiply by b1 b2 < 0 flips)
        // (c1 - a1 x) * b2 >= (c2 - a2 x) * b1
        var A = -lo.a * up.b + up.a * lo.b;      // coefficient of x on the left after moving
        var C = up.c * lo.b - lo.c * up.b;        // constant
        onX.push({ a: -A, b: 0, c: -C, src: 'combined' });
      }
    }
    // one variable left: a x <= c
    var loB = -Infinity, upB = Infinity;
    for (i = 0; i < onX.length; i++) {
      var q = onX[i];
      if (Math.abs(q.a) < 1e-12) { if (q.c < -1e-9 * Math.max(1, Math.abs(q.c))) return false; continue; }
      var v = q.c / q.a;
      if (q.a > 0) upB = Math.min(upB, v); else loB = Math.max(loB, v);
    }
    if (loB > upB + 1e-9 * Math.max(1, Math.abs(loB), Math.abs(upB))) return false;
    return true;
  }

  function intersect(r1, r2) {
    var det = r1.a * r2.b - r2.a * r1.b;
    if (Math.abs(det) < 1e-12) return null;
    return { x: (r1.c * r2.b - r2.c * r1.b) / det, y: (r1.a * r2.c - r2.a * r1.c) / det };
  }

  function vertices(rows) {
    var out = [], i, j, k;
    for (i = 0; i < rows.length; i++) {
      for (j = i + 1; j < rows.length; j++) {
        var p = intersect(rows[i], rows[j]);
        if (!p) continue;
        var good = true;
        for (k = 0; k < rows.length; k++) if (!holds(rows[k], p.x, p.y)) { good = false; break; }
        if (!good) continue;
        var dup = false;
        for (k = 0; k < out.length; k++) if (Math.abs(out[k].x - p.x) < 1e-7 && Math.abs(out[k].y - p.y) < 1e-7) { dup = true; break; }
        if (!dup) out.push(p);
      }
    }
    return out;
  }

  // Directions the feasible region can run away in; if the objective improves along one, the LP is unbounded.
  function unboundedDir(rows, p, q, sense) {
    var cand = [{ x: 1, y: 0 }, { x: 0, y: 1 }, { x: -1, y: 0 }, { x: 0, y: -1 }], i, k;
    for (i = 0; i < rows.length; i++) {
      if (Math.abs(rows[i].a) < 1e-12 && Math.abs(rows[i].b) < 1e-12) continue;
      cand.push({ x: rows[i].b, y: -rows[i].a });
      cand.push({ x: -rows[i].b, y: rows[i].a });
    }
    var sign = sense === 'min' ? -1 : 1;
    for (i = 0; i < cand.length; i++) {
      var d = cand[i], len = Math.sqrt(d.x * d.x + d.y * d.y);
      if (!(len > 1e-12)) continue;
      var dx = d.x / len, dy = d.y / len, ok = true;
      for (k = 0; k < rows.length; k++) {
        if (rows[k].a * dx + rows[k].b * dy > 1e-9) { ok = false; break; }
      }
      if (!ok) continue;
      if (sign * (p * dx + q * dy) > 1e-9) return { x: dx, y: dy };
    }
    return null;
  }

  function solve(text, p, q, sense, nonneg) {
    var parsed = parseAll(text);
    if (parsed.bad.length) return { ok: false, reason: 'Cannot read ' + parsed.bad[0] };
    if (!fin(p) || !fin(q)) return { ok: false, reason: 'The objective coefficients must be numbers.' };
    if (!parsed.constraints.length && !nonneg) return { ok: false, reason: 'Type at least one constraint, or keep x ≥ 0 and y ≥ 0 switched on.' };
    var rows = toRows(parsed.constraints, nonneg);
    if (!feasible(rows)) return { ok: false, reason: 'No point satisfies every constraint: the region is empty.', infeasible: true, rows: rows };
    var verts = vertices(rows);
    var sign = sense === 'min' ? -1 : 1;
    var bestVal = null, best = [], i;
    for (i = 0; i < verts.length; i++) {
      var v = p * verts[i].x + q * verts[i].y;
      if (bestVal === null || sign * v > sign * bestVal + 1e-9) { bestVal = v; best = [verts[i]]; }
      else if (Math.abs(v - bestVal) <= 1e-9 * Math.max(1, Math.abs(bestVal))) best.push(verts[i]);
    }
    var ray = unboundedDir(rows, p, q, sense);
    return {
      ok: true, rows: rows, constraints: parsed.constraints, vertices: verts, best: best, bestVal: bestVal,
      unbounded: !!ray, ray: ray, sense: sense, p: p, q: q
    };
  }

  function checkPoint(text, x, y, nonneg) {
    var parsed = parseAll(text);
    if (parsed.bad.length) return { ok: false, reason: 'Cannot read ' + parsed.bad[0] };
    var rows = toRows(parsed.constraints, nonneg);
    var bad = [], i;
    for (i = 0; i < rows.length; i++) if (!holds(rows[i], x, y)) bad.push(rows[i].src);
    return { ok: true, feasible: bad.length === 0, violations: bad, count: rows.length };
  }

  function objectiveText(p, q) {
    function t(c, name) {
      var v = Math.round(c * 1e6) / 1e6;
      if (v === 0) return null;
      var mag = Math.abs(v);
      var body = mag === 1 ? name : String(mag) + name;
      return { neg: v < 0, body: body };
    }
    var a = t(p, 'x'), b = t(q, 'y'), out = '';
    if (a) out = (a.neg ? '−' : '') + a.body;
    if (b) out = out === '' ? (b.neg ? '−' : '') + b.body : out + (b.neg ? ' − ' : ' + ') + b.body;
    return out === '' ? '0' : out;
  }

  return { parseExpr: parseExpr, parseConstraint: parseConstraint, parseAll: parseAll, toRows: toRows, feasible: feasible, vertices: vertices, solve: solve, checkPoint: checkPoint, objectiveText: objectiveText };
});
