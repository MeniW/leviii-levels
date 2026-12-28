"use strict";

function windowAt(bars, i, W) {
  let hh = -Infinity, ll = Infinity;
  for (let j = Math.max(0, i - W); j < i; j++) { if (bars[j].h > hh) hh = bars[j].h; if (bars[j].l < ll) ll = bars[j].l; }
  return { hh, ll };
}
function analyze(bars, amt, hours, near) {
  const W = hours * 2, i = bars.length - 1, cur = bars[i], price = cur.c;
  const { hh, ll } = windowAt(bars, i, W);
  const sLevel = hh - amt, lLevel = ll + amt;
  const signals = [];
  const push = s => { const p = signals.filter(x => x.side === s.side).pop(); if (!p || Math.abs(p.price - s.price) > 0.5) signals.push(s); else if (s.live) p.live = false; };
  for (let j = Math.max(W, i - 96); j <= i; j++) {
    const w = windowAt(bars, j, W), b = bars[j];
    if (b.o > w.hh - amt && b.l <= w.hh - amt) push({ t: b.t, side: "short", price: w.hh - amt, live: j === i });
    if (b.o < w.ll + amt && b.h >= w.ll + amt) push({ t: b.t, side: "long", price: w.ll + amt, live: j === i });
  }
  const path = [];
  for (let k = 1; k <= W; k++) {
    let a = -Infinity, b = Infinity;
    for (let j = Math.max(0, i - W + k); j <= i; j++) { if (bars[j].h > a) a = bars[j].h; if (bars[j].l < b) b = bars[j].l; }
    path.push({ k, s: a - amt, l: b + amt });
  }
  const step = i > 0 ? cur.t - bars[i - 1].t : 0;
  const nextFor = short => {
    const level = short ? sLevel : lLevel, dist = short ? price - level : level - price;
    if (signals.some(s => s.live && s.side === (short ? "short" : "long"))) return { state: "fire", level, dist: 0, done: 1, next: null };
    if (dist > 0) {
      const done = Math.min(1, Math.max(0, (short ? hh - price : price - ll) / amt));
      return { state: near > 0 && dist <= near ? "near" : "armed", level, dist, done, next: null };
    }
    const q = path.find(x => short ? x.s < price : x.l > price);
    return { state: "wait", level, dist, done: 0, next: q ? { k: q.k, level: short ? q.s : q.l, t: cur.t + q.k * step } : null };
  };
  return { price, cur, hh, ll, sLevel, lLevel, signals, path, next: { short: nextFor(true), long: nextFor(false) } };
}

const HOUR = 3600000;
const CHART_RANGES = { day: 24 * HOUR, week: 7 * 24 * HOUR, month: 30 * 24 * HOUR };
const CHART_STEPS = { "15m": HOUR / 4, "1h": HOUR, "4h": 4 * HOUR };
const PAGE_MAX = 1000;
function chartPlan(range, step, now) {
  const ms = CHART_STEPS[step], span = CHART_RANGES[range];
  if (!ms || !span) throw new Error("unknown chart choice: " + range + " / " + step);
  const count = Math.ceil(span / ms), end = Math.floor(now / ms) * ms, first = end - (count - 1) * ms, pages = [];
  for (let s = first; s <= end; s += PAGE_MAX * ms) {
    const limit = Math.min(PAGE_MAX, (end - s) / ms + 1);
    pages.push({ start: s, end: s + (limit - 1) * ms, limit });
  }
  return { ms, count, first, end, pages };
}
function mergeBars(lists, first) {
  const byT = new Map();
  for (const list of lists) for (const b of list) if (b.t >= first) byT.set(b.t, b);
  return [...byT.values()].sort((p, q) => p.t - q.t);
}
function rangeStats(bars) {
  let hi = -Infinity, lo = Infinity, hiT = 0, loT = 0;
  for (const b of bars) { if (b.h > hi) { hi = b.h; hiT = b.t; } if (b.l < lo) { lo = b.l; loT = b.t; } }
  const open = bars[0].o, close = bars[bars.length - 1].c;
  return { open, close, hi, hiT, lo, loT, change: close - open, pct: (close - open) / open * 100 };
}

function ladder(p) {
  let Q = 0, cost = 0, M = 0, price = p.entry; const rows = [];
  for (let k = 0; k < p.mults.length; k++) {
    const add = p.base * p.mults[k], q = add * p.lev / price;
    Q += q; cost += q * price; M += add;
    const avg = cost / Q;
    const liq = p.side === "short" ? (M + cost) / (Q * (1 + p.mmr)) : (cost - M) / (Q * (1 - p.mmr));
    const tp = p.side === "short" ? avg - p.tp * M / Q : avg + p.tp * M / Q;
    rows.push({ k, add, price, avg, liq, total: M, tp });
    price = price + p.f * (liq - price);
  }
  return rows;
}

function positionLadder(p) {
  const short = p.side === "short";
  if (!((p.qty > 0 || p.size > 0) && p.margin > 0 && p.avg > 0 && p.liq > 0 && p.lev > 0)) return null;
  if (short ? p.liq <= p.avg : p.liq >= p.avg) return null;
  let Q = p.qty || p.size / p.avg, cost = Q * p.avg, M = p.margin;
  const mmr = short ? (cost + M) / (Q * p.liq) - 1 : 1 - (cost - M) / (Q * p.liq);
  if (!(mmr >= 0 && mmr < 0.5)) return null;
  const liqOf = () => short ? (M + cost) / (Q * (1 + mmr)) : (cost - M) / (Q * (1 - mmr));
  const tpOf = () => short ? cost / Q - p.tp * M / Q : cost / Q + p.tp * M / Q;
  const rows = [{ k: 0, add: M, value: cost, price: p.avg, avg: p.avg, liq: liqOf(), total: M, tp: tpOf() }];
  const base = p.margin;
  let last = p.avg, liq = rows[0].liq;
  for (let k = 0; k < p.adds.length; k++) {
    const price = last + p.f * (liq - last), add = base * p.adds[k], value = add * p.lev, q = value / price;
    Q += q; cost += value; M += add;
    liq = liqOf();
    rows.push({ k: k + 1, add, value, price, avg: cost / Q, liq, total: M, tp: tpOf() });
    last = price;
  }
  rows.mmr = mmr;
  return rows;
}

function positionNow(p, price, rate, last) {
  const short = p.side === "short", Q = p.qty || p.size / p.avg;
  const pnl = short ? Q * (p.avg - price) : Q * (price - p.avg);
  const toLiq = (short ? p.liq - price : price - p.liq) / price * 100;
  const used = Math.min(1, Math.max(0, (short ? price - p.avg : p.avg - price) / Math.abs(p.avg - p.liq)));
  const equity = p.margin + pnl;
  const ratio = rate == null ? null : equity > 0 ? rate * Q * price / equity * 100 : 100;
  const open = p.lev > 0 ? Q * p.avg / p.lev : 0;
  const base = open > 0 && p.margin > open * 1.01 ? open : p.margin;
  return { pnl, roi: pnl / base * 100, toLiq, used, qty: Q, value: Q * (last || price), ratio };
}
function chartTips(days, p, price) {
  const short = p.side === "short", Q = p.qty || p.size / p.avg;
  if (!(Q > 0 && price > 0 && p.margin > 0)) return [];
  const cand = [{ key: "tp", price: short ? p.avg - p.tp * p.margin / Q : p.avg + p.tp * p.margin / Q }];
  for (const [key, n] of [["d1", 1], ["d7", 7], ["d30", 30]]) {
    const xs = (days || []).slice(-n);
    if (xs.length) cand.push({ key, price: short ? Math.min(...xs.map(b => b.l)) : Math.max(...xs.map(b => b.h)) });
  }
  const pts = [];
  for (const c of cand) {
    if (!(c.price > 0) || (short ? c.price >= price : c.price <= price)) continue;
    const same = pts.find(x => Math.abs(x.price - c.price) <= c.price * 1e-9);
    if (same) { same.keys.push(c.key); continue; }
    const s = positionNow(p, c.price);
    pts.push({ keys: [c.key], price: c.price, dist: Math.abs(c.price - price) / price * 100, pnl: s.pnl, roi: s.roi });
  }
  return pts.sort((a, b) => a.dist - b.dist);
}
function mexcQty(size, fair, step = 0.0001) {
  return Math.round(size / fair / step) * step;
}
const MEXC_RATIO_RATE = 0.0014;

function mexcAvg(shown, fair, pnl, qty, side) {
  if (!(shown > 0 && fair > 0 && qty > 0 && Number.isFinite(pnl))) return shown;
  const avg = side === "short" ? fair + pnl / qty : fair - pnl / qty;
  return Math.abs(avg - shown) / shown <= 0.005 ? avg : shown;
}

function ratioRate(ratioPct, margin, pnl, qty, fair) {
  const r = ratioPct / 100 * (margin + pnl) / (qty * fair);
  return r > 0 && r < 0.5 ? r : null;
}

const CYCLES = [
  { peak: "2017-12-17", peakP: 19798.68, bottom: "2018-12-15", bottomP: 3156.26, next: "2021-11-10", nextP: 69000.0 },
  { peak: "2021-11-10", peakP: 69000.0, bottom: "2022-11-21", bottomP: 15476.0, next: "2025-10-06", nextP: 126199.63 },
];
const CYCLE = { downFrom: 363, downTo: 410, up: 1064, from: 1050, to: 1070 };
const DAY = 86400000;
const dayOf = t => Math.floor(t / DAY);
const daysBetween = (a, b) => dayOf(b) - dayOf(a);
const isoDay = t => new Date(dayOf(t) * DAY).toISOString().slice(0, 10);

function cycleClock(days, now, price) {
  if (!days || days.length < 2) return null;
  let pi = 0;
  for (let i = 1; i < days.length; i++) if (days[i].h > days[pi].h) pi = i;
  const peak = { t: days[pi].t, p: days[pi].h }, p0 = dayOf(peak.t) * DAY, sincePeak = daysBetween(peak.t, now);
  let bi = -1;
  for (let i = pi + 1; i < days.length; i++) if (bi < 0 || days[i].l < days[bi].l) bi = i;
  const out = { peak, sincePeak, bottomFrom: p0 + CYCLE.downFrom * DAY, bottomTo: p0 + CYCLE.downTo * DAY,
    bottomState: sincePeak < CYCLE.downFrom ? "before" : sincePeak <= CYCLE.downTo ? "window" : "past",
    newHigh: price != null && price > peak.p, bottom: null };
  if (bi < 0) return out;
  const b = { t: days[bi].t, p: days[bi].l }, b0 = dayOf(b.t) * DAY;
  const day = daysBetween(b.t, now), bottomDay = daysBetween(peak.t, b.t);
  Object.assign(out, {
    bottom: b, bottomDay, bottomIn: bottomDay >= CYCLE.downFrom && bottomDay <= CYCLE.downTo,
    sinceBottom: day, fall: 1 - b.p / peak.p,
    from: b0 + CYCLE.from * DAY, mid: b0 + CYCLE.up * DAY, to: b0 + CYCLE.to * DAY,
    left: CYCLE.from - day, state: day < CYCLE.from ? "count" : day <= CYCLE.to ? "window" : "past",
  });
  return out;
}

function flowSummary(days, n) {
  const recent = days.slice(-n), last15 = days.slice(-15), add = xs => xs.reduce((s, x) => s + x.m, 0);
  const sign = days.length ? Math.sign(days[days.length - 1].m) : 0;
  let streak = 0;
  for (let i = days.length - 1; sign !== 0 && i >= 0 && Math.sign(days[i].m) === sign; i--) streak++;
  return { recent, sum: add(recent), last15, sum15: add(last15), outs: last15.filter(x => x.m < 0).length,
    ins: last15.filter(x => x.m > 0).length, streak, streakSide: sign < 0 ? "out" : sign > 0 ? "in" : null };
}

const FALL = { look: 7, drop: 0.15, near: 0.02, cases: 39, bounce: [0.021, 0.051, 0.081, 0.17], back: 0.87, backRed: 0.88, backAny: 0.72 };
function fallContext(daily, price) {
  const i = daily.length - 1, L = FALL.look;
  if (i < L + 1) return null;
  let top = -Infinity, low = Infinity;
  for (let j = i - L - 1; j < i; j++) top = Math.max(top, daily[j].h);
  for (let j = i - L; j <= i; j++) low = Math.min(low, daily[j].l);
  const today = daily[i], px = price || today.c, fall = 1 - daily[i - 1].c / top;
  return { top, low: Math.min(low, px), fall, sharp: fall >= FALL.drop, green: px > today.o, open: today.o, price: px,
    backTo: Math.min(low, px) * (1 + FALL.near), bounce: FALL.bounce.map(q => px * (1 + q)), closesAt: today.t + 86400000 };
}

const LEVI = { conf: 1.625, bl: 1, dca: [3.125, 4.375, 5.2, 5.7], tp: 4.6, tp20: 3.3, tp40: 1.3, sl: 5.5,
  cool: 8 * 3600000, n: 48, ema: 200, sizes: [1, 1, 2, 4, 8], max: 5 };
function leviEma(xs, n) { let a = xs[0]; const k = 2 / (n + 1); for (let i = 1; i < xs.length; i++) a += k * (xs[i] - a); return a; }
function levi(bars, from, skip) {
  const skipped = new Set(skip || []);
  const L = LEVI, hs = [], ls = [], CL = [];
  let tr = [], state = 0, confL = null, lastLoss = -1e18, tstart = null, mn = null, ent = [], part = [];
  let orders = [], reb = false, lastWasLow = false;
  const cycles = [], log = [];
  const avg = () => { let q = 0, v = 0; for (const [p, x] of tr) { q += x; v += x * p; } return v / q; };
  const ok = () => { const xs = CL.slice(-400); return CL[CL.length - 1] > leviEma(xs, L.ema); };
  const ordersAt = t => {
    if (!tr.length) return state === 1 ? [["entry", confL * (1 + L.bl / 100)]] : [];
    const n = tr.length, a = avg(), d = (t - tstart) / 864e5;
    const o = [["tp", a * (1 + (d >= 40 ? L.tp40 : d >= 20 ? L.tp20 : L.tp) / 100)]];
    if (n < L.max) o.push(["dca", a * (1 - L.dca[n - 1] / 100)]);
    if (n === 5) o.push(["tp5", a * (1 + L.tp40 / 100)]);
    if (n === 1 || n === 2 || n === 5 || d >= 40 || n === L.max) o.push(["stop", a * (1 - L.sl / 100)]);
    return o;
  };
  for (const { t, o, h, l, c } of bars) {
    hs.push(h); ls.push(l); CL.push(c);
    if (t >= from && orders.length) {
      const path = Math.abs(o - l) < Math.abs(h - o) ? [o, l, h, c] : [o, h, l, c];
      for (let s = 0; s < 3; s++) {
        let a0 = path[s]; const b0 = path[s + 1];
        while (orders.length) {
          const up = b0 >= a0; let hit = null;
          for (const [kind, lev] of orders) {
            if ((kind === "tp" || kind === "tp5") && up && a0 <= lev && lev <= b0) { if (!hit || lev < hit[1]) hit = [kind, lev]; }
            if ((kind === "entry" || kind === "dca" || kind === "stop") && !up && b0 <= lev && lev <= a0) { if (!hit || lev > hit[1]) hit = [kind, lev]; }
          }
          if (!hit) break;
          const [kind, lev] = hit;
          if (kind === "entry" && skipped.has(t)) { state = 0; confL = null; orders = []; a0 = lev; continue; }
          log.push({ t, kind, price: lev });
          if (kind === "entry") { tr = [[lev, L.sizes[0] / lev]]; tstart = t; mn = lev; ent = [lev]; }
          else if (kind === "dca") { tr.push([lev, L.sizes[tr.length] / lev]); ent.push(lev); }
          else if (kind === "tp5") { const [pr, q] = tr.pop(); part.push(q * (lev - pr)); }
          else {
            const p = tr.reduce((s2, [pr, q]) => s2 + q * (lev - pr), 0) + part.reduce((s2, x) => s2 + x, 0);
            cycles.push({ start: tstart, end: t, entries: ent.slice(), avg: avg(), min: mn, exit: lev, pnl: p, why: kind });
            part = [];
            if (p < 0) lastLoss = t;
            reb = kind === "tp";
            tr = []; state = 0; confL = null;
          }
          orders = tr.length ? ordersAt(t) : [];
          a0 = lev;
        }
      }
    }
    if (tr.length) mn = Math.min(mn, l);
    const HH = Math.max(...hs.slice(-L.n)), LL = Math.min(...ls.slice(-L.n));
    if (l === LL) lastWasLow = true;
    if (h === HH) lastWasLow = false;
    if (!tr.length && t >= from && reb && ok()) {
      if (skipped.has(t)) reb = false;
      else { tr = [[c, L.sizes[0] / c]]; tstart = t; mn = c; ent = [c]; reb = false; state = 0; confL = null; log.push({ t, kind: "entry", price: c }); }
    }
    if (!tr.length && t >= from) {
      if (state === 1 && l < confL * (1 - 0.000125)) { state = 0; confL = null; }
      if (state === 0 && lastWasLow && h >= LL * (1 + L.conf / 100) && t - lastLoss >= L.cool && ok()) { state = 1; confL = LL; }
    }
    orders = ordersAt(t);
  }
  const last = bars[bars.length - 1], LL = Math.min(...ls.slice(-L.n)), ema = leviEma(CL.slice(-400), L.ema);
  let open = null;
  if (tr.length) {
    const a = avg(), q = tr.reduce((s, x) => s + x[1], 0), get = k => (orders.find(x => x[0] === k) || [])[1];
    open = { entries: ent.slice(), n: tr.length, avg: a, since: tstart, days: (last.t - tstart) / 864e5, min: mn,
      tp: get("tp"), dca: get("dca"), stop: get("stop"), tp5: get("tp5"), size: tr.reduce((s, x) => s + x[1] * x[0], 0),
      pnl: q * last.c - tr.reduce((s, x) => s + x[1] * x[0], 0) + part.reduce((s, x) => s + x, 0) };
  }
  return { cycles, log, open, state: state === 1 ? "armed" : "wait", entry: state === 1 ? confL * (1 + L.bl / 100) : null, confL,
    low: LL, confirm: LL * (1 + L.conf / 100), lastWasLow, ema, above: last.c > ema,
    coolUntil: lastLoss + L.cool > last.t ? lastLoss + L.cool : null, rebuy: reb && !tr.length };
}

const LEVI_BASE = 1000, LEVI_LEV = 17;
function leviView(r, price, near) {
  const v = { ema: r.ema, above: r.above, low: r.low, confirm: r.confirm };
  if (r.open) {
    const o = r.open, units = o.entries.reduce((s, x, i) => s + LEVI.sizes[i], 0);
    const q = o.size / o.avg;
    const now = q * price - o.size;
    const nextTo = [["tp", o.tp5 || o.tp], ["dca", o.dca], ["stop", o.stop]].filter(x => x[1] > 0)
      .map(([k, lv]) => ({ k, level: lv, dist: Math.abs(price - lv) })).sort((a, b) => a.dist - b.dist);
    return { ...v, state: "trade", n: o.n, entries: o.entries, avg: o.avg, since: o.since, days: o.days, tp: o.tp, tp5: o.tp5,
      dca: o.dca, dcaMargin: o.n < LEVI.max ? LEVI.sizes[o.n] * LEVI_BASE : null, stop: o.stop,
      margin: units * LEVI_BASE, pnl: now * LEVI_BASE * LEVI_LEV, roi: now / units * LEVI_LEV * 100,
      next: nextTo[0] || null, near: !!nextTo[0] && nextTo[0].dist <= near };
  }
  if (r.state === "armed") {
    const dist = price - r.entry;
    return { ...v, state: dist <= near ? "near" : "armed", level: r.entry, dist, done: Math.max(0, Math.min(1, 1 - dist / (r.confirm - r.entry || 1))) };
  }
  if (r.coolUntil) return { ...v, state: "cool", until: r.coolUntil };
  if (r.rebuy) return { ...v, state: "below", level: r.ema, dist: r.ema - price };
  if (r.lastWasLow) {
    const span = r.confirm - r.low;
    return { ...v, state: "rise", level: r.confirm, dist: r.confirm - price, done: Math.max(0, Math.min(1, (price - r.low) / span)) };
  }
  return { ...v, state: "low", level: r.low, dist: price - r.low };
}

const L84 = { conf: 1300, off: 800, cancel: 10, dca: [2500, 3500], dca3: 5.2, tp: 4.6, tp20: 3.3, tp40: 1.3, sl: 5.5,
  cool: 8 * 3600000, n: 48, sizes: [1, 1, 2, 4], max: 4 };
function levi84(bars, from, skip) {
  const L = L84, skipped = new Set(skip || []), hs = [], ls = [];
  let tr = [], state = 0, confH = null, lastLoss = -1e18, tstart = null, mx = null, ent = [], orders = [], lastWasHigh = false, armedAt = null, dropped = null;
  const cycles = [], log = [];
  const avg = () => { let q = 0, v = 0; for (const [p, x] of tr) { q += x; v += x * p; } return v / q; };
  const ordersAt = t => {
    if (!tr.length) return state === 1 ? [["entry", confH - L.off]] : [];
    const n = tr.length, a = avg(), d = (t - tstart) / 864e5;
    const o = [["tp", a * (1 - (d >= 40 ? L.tp40 : d >= 20 ? L.tp20 : L.tp) / 100)]];
    if (n < L.max) o.push(["dca", n < 3 ? a + L.dca[n - 1] : a * (1 + L.dca3 / 100)]);
    if (n !== 3) o.push(["stop", a * (1 + L.sl / 100)]);
    return o;
  };
  const close = (t, lev, why) => {
    const p = tr.reduce((s2, [pr, q]) => s2 + q * (pr - lev), 0);
    log.push({ t, kind: why, price: lev });
    cycles.push({ start: tstart, end: t, entries: ent.slice(), avg: avg(), max: mx, exit: lev, pnl: p, why });
    if (p < 0) lastLoss = t;
    tr = []; state = 0; confH = null; orders = [];
  };
  for (const { t, o, h, l, c } of bars) {
    hs.push(h); ls.push(l);
    if (t >= from && orders.length) {
      const path = Math.abs(h - o) < Math.abs(o - l) ? [o, h, l, c] : [o, l, h, c];
      for (let s = 0; s < 3; s++) {
        let a0 = path[s]; const b0 = path[s + 1]; let filled = false;
        while (orders.length) {
          const up = b0 >= a0; let hit = null;
          for (const od of orders) {
            const [kind, lev] = od;
            if (kind === "tp" ? !up && b0 <= lev && lev <= a0 : up && a0 <= lev && lev <= b0)
              if (!hit || (up ? lev < hit[1] : lev > hit[1])) hit = od;
          }
          if (!hit) break;
          const [kind, lev] = hit;
          if (kind === "entry" || kind === "dca") {
            if (kind === "entry" && skipped.has(t)) { state = 0; dropped = confH; confH = null; orders = []; a0 = lev; continue; }
            log.push({ t, kind, price: lev });
            if (kind === "entry") { tr = [[lev, L.sizes[0] / lev]]; tstart = t; mx = lev; ent = [lev]; }
            else { tr.push([lev, L.sizes[tr.length] / lev]); ent.push(lev); }
            orders = orders.filter(x => x !== hit && x[0] !== "entry");
            filled = true; a0 = lev; continue;
          }
          close(t, lev, kind); a0 = lev;
        }
        if (filled && tr.length) orders = ordersAt(t);
      }
    }
    if (tr.length) mx = Math.max(mx, h);
    const HH = Math.max(...hs.slice(-L.n)), LL = Math.min(...ls.slice(-L.n));
    if (h === HH) lastWasHigh = true;
    if (l === LL) lastWasHigh = false;
    if (!tr.length && t >= from) {
      if (state === 0 && lastWasHigh && l <= HH - L.conf && t - lastLoss >= L.cool && HH !== dropped) { state = 1; confH = HH; armedAt = t; }
      if (state === 1 && armedAt === t && skipped.has(t)) { state = 0; dropped = confH; confH = null; }
      if (state === 1 && h > confH + L.cancel) { state = 0; confH = null; }
    } else state = 0;
    orders = ordersAt(t);
    if (tr.length) {
      const a = avg();
      if ((t - tstart) / 864e5 >= 40 && c <= a * (1 - L.tp40 / 100)) orders = orders.filter(x => x[0] !== "stop").concat([["stop", a * (1 - L.tp40 / 100)]]);
    }
  }
  const last = bars[bars.length - 1], HH = Math.max(...hs.slice(-L.n));
  let open = null;
  if (tr.length) {
    const a = avg(), q = tr.reduce((s, x) => s + x[1], 0), get = k => (orders.find(x => x[0] === k) || [])[1];
    open = { entries: ent.slice(), n: tr.length, avg: a, since: tstart, days: (last.t - tstart) / 864e5, max: mx,
      tp: get("tp"), dca: get("dca"), stop: get("stop"), locked: get("stop") != null && get("stop") < a,
      size: tr.reduce((s, x) => s + x[1] * x[0], 0), pnl: tr.reduce((s, x) => s + x[1] * x[0], 0) - q * last.c };
  }
  return { cycles, log, open, state: state === 1 ? "armed" : "wait", entry: state === 1 ? confH - L.off : null, confH, armedAt: state === 1 ? armedAt : null,
    high: HH, confirm: HH - L.conf, lastWasHigh, coolUntil: lastLoss + L.cool > last.t ? lastLoss + L.cool : null };
}
const LINE_NAME = { tp: "יעד הרווח", dca: "ההוספה הבאה", stop: "סטופ", avg: "ממוצע הכניסה", high: "שיא 24 שעות", low: "שפל 24 שעות",
  fall: "מחיר האישור", rise: "מחיר האישור", below: "ממוצע 200 נרות" };
function chartLines(v, v84) {
  const out = [];
  for (const [side, x] of [["short", v84], ["long", v]]) {
    const add = (name, level, main) => { if (level > 0) out.push({ side, name, level, main }); };
    if (!x || x.state === "cool") continue;
    if (x.state === "trade") for (const [k, level] of [["tp", x.tp5 || x.tp], ["dca", x.dca], ["stop", x.stop], ["avg", x.avg]])
      add(LINE_NAME[k], level, !!x.next && x.next.k === k);
    else add(x.state === "near" || x.state === "armed" ? (side === "short" ? "פקודת מכירה" : "פקודת קנייה") : LINE_NAME[x.state], x.level, true);
  }
  return out;
}
function methodEvents(r, r84) {
  return [...r84.log.map(e => ({ ...e, side: "short" })), ...r.log.map(e => ({ ...e, side: "long" }))].sort((a, b) => a.t - b.t);
}

function levi84Setup(bars) {
  const b = bars.slice(-L84.n);
  let hi = 0, lo = 0;
  b.forEach((x, i) => { if (x.h >= b[hi].h) hi = i; if (x.l <= b[lo].l) lo = i; });
  const high = b[hi].h, entry = high - L84.off;
  return { high, confirm: high - L84.conf, entry, highLast: hi > lo, tp: entry * (1 - L84.tp / 100), dca: entry + L84.dca[0], stop: entry * (1 + L84.sl / 100) };
}
function levi84View(r, price, near) {
  const v = { high: r.high, confirm: r.confirm };
  if (r.open) {
    const o = r.open, units = o.entries.reduce((s, x, i) => s + L84.sizes[i], 0), q = o.size / o.avg, now = o.size - q * price;
    const nextTo = [["tp", o.tp], ["dca", o.dca], ["stop", o.stop]].filter(x => x[1] > 0)
      .map(([k, lv]) => ({ k, level: lv, dist: Math.abs(price - lv) })).sort((a, b) => a.dist - b.dist);
    return { ...v, state: "trade", n: o.n, entries: o.entries, avg: o.avg, since: o.since, days: o.days, tp: o.tp, dca: o.dca,
      dcaMargin: o.n < L84.max ? L84.sizes[o.n] * LEVI_BASE : null, stop: o.stop, locked: o.locked,
      margin: units * LEVI_BASE, pnl: now * LEVI_BASE * LEVI_LEV, roi: now / units * LEVI_LEV * 100,
      next: nextTo[0] || null, near: !!nextTo[0] && nextTo[0].dist <= near };
  }
  if (r.state === "armed") {
    const dist = r.entry - price;
    return { ...v, state: dist <= near ? "near" : "armed", level: r.entry, dist };
  }
  if (r.coolUntil) return { ...v, state: "cool", until: r.coolUntil };
  if (r.lastWasHigh) return { ...v, state: "fall", level: r.confirm, dist: price - r.confirm,
    done: Math.max(0, Math.min(1, (r.high - price) / L84.conf)) };
  return { ...v, state: "high", level: r.high, dist: r.high - price };
}

const METHOD = { tp: 0.047, add: 0.0505, days: 4, lev: 17 };
function lastTrade(bars, amt, hours, now) {
  const W = hours * 2, step = bars.length > 1 ? bars[1].t - bars[0].t : 1800000;
  const span = METHOD.days * 86400000;
  let trade = null;
  for (let j = W; j < bars.length; j++) {
    const b = bars[j];
    if (trade && !trade.end) {
      if (b.t >= trade.t + span) { trade.end = { why: "time", t: trade.t + span }; }
      else {
        const dn = b.l <= trade.tpPrice, up = b.h >= trade.addPrice;
        if (dn || up) trade.end = { why: dn && up ? "both" : dn ? "tp" : "add", t: b.t };
        else { trade.best = Math.min(trade.best, b.l); trade.worst = Math.max(trade.worst, b.h); }
        continue;
      }
    }
    const lv = windowAt(bars, j, W).hh - amt;
    if (b.o > lv && b.l <= lv) {
      trade = { t: b.t, price: lv, tpPrice: lv * (1 - METHOD.tp), addPrice: lv * (1 + METHOD.add),
        deadline: b.t + span, best: lv, worst: lv, end: null };
    }
  }
  if (!trade) return null;
  const last = bars[bars.length - 1], t = now || last.t + step;
  if (!trade.end && t >= trade.deadline) trade.end = { why: "time", t: trade.deadline };
  const price = last.c;
  return { ...trade, open: !trade.end, now: price, move: (trade.price - price) / trade.price,
    marginMove: (trade.price - price) / trade.price * METHOD.lev, elapsed: Math.min(t, trade.deadline) - trade.t, span };
}

function fgZone(v) {
  return v <= 24 ? { key: "xfear", he: "פחד קיצוני" } : v <= 44 ? { key: "fear", he: "פחד" } : v <= 55 ? { key: "neutral", he: "ניטרלי" }
    : v <= 75 ? { key: "greed", he: "חמדנות" } : { key: "xgreed", he: "חמדנות קיצונית" };
}

const TZ = "Asia/Jerusalem";
function ilOffset(t) {
  const p = new Intl.DateTimeFormat("en-US", { timeZone: TZ, hourCycle: "h23", year: "numeric", month: "numeric", day: "numeric", hour: "numeric", minute: "numeric" }).formatToParts(new Date(t));
  const g = k => +p.find(x => x.type === k).value;
  return (Date.UTC(g("year"), g("month") - 1, g("day"), g("hour") % 24, g("minute")) - Math.floor(t / 60000) * 60000) / 60000;
}
function ilParts(t) {
  const d = new Date(t + ilOffset(t) * 60000);
  return { h: d.getUTCHours(), m: d.getUTCMinutes(), day: d.getUTCDate(), month: d.getUTCMonth() + 1 };
}

function takerFlow(bars, hours) {
  const n = Math.min(bars.length, hours * 2), xs = bars.slice(-n);
  if (!xs.length || xs.some(b => typeof b.v !== "number" || typeof b.tb !== "number" || !isFinite(b.v) || !isFinite(b.tb))) return null;
  const sum = (a, k) => a.reduce((s, b) => s + b[k], 0);
  const share = a => { const v = sum(a, "v"); return v ? sum(a, "tb") / v : 0.5; };
  const hourly = [];
  for (let i = xs.length % 2; i < xs.length; i += 2) hourly.push({ t: xs[i].t, share: share(xs.slice(i, i + 2)) });
  return { share: share(xs), net: 2 * sum(xs, "tb") - sum(xs, "v"), volume: sum(xs, "v"),
    lastHour: share(xs.slice(-2)), hourly };
}
