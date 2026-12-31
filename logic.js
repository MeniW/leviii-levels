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

function entryMargin(p) {
  const open = p.lev > 0 ? (p.qty || p.size / p.avg) * p.avg / p.lev : 0;
  return open > 0 && p.margin > open * 1.01 ? open : p.margin;
}
function positionLadder(p) {
  const short = p.side === "short";
  if (!((p.qty > 0 || p.size > 0) && p.margin > 0 && p.avg > 0 && p.liq > 0 && p.lev > 0)) return null;
  if (short ? p.liq <= p.avg : p.liq >= p.avg) return null;
  let Q = p.qty || p.size / p.avg, cost = Q * p.avg, M = p.margin;
  const mmr = short ? (cost + M) / (Q * p.liq) - 1 : 1 - (cost - M) / (Q * p.liq);
  if (!(mmr >= 0 && mmr < 0.5)) return null;
  const liqOf = () => short ? (M + cost) / (Q * (1 + mmr)) : (cost - M) / (Q * (1 - mmr));
  const base = entryMargin(p), extra = p.margin - base;
  const tpOf = () => (cost + (short ? -1 : 1) * p.tp * (M - extra)) / Q;
  const rows = [{ k: 0, add: M, value: cost, price: p.avg, avg: p.avg, liq: liqOf(), total: M, tp: tpOf() }];
  let last = p.avg, liq = rows[0].liq;
  for (let k = 0; k < p.adds.length; k++) {
    const price = last + p.f * (liq - last), add = base * p.adds[k], value = add * p.lev, q = value / price;
    Q += q; cost += value; M += add;
    liq = liqOf();
    rows.push({ k: k + 1, add, value, price, avg: cost / Q, liq, total: M, tp: tpOf() });
    last = price;
  }
  rows.mmr = mmr; rows.entry = base; rows.extra = extra;
  return rows;
}

function positionNow(p, price, rate, last) {
  const short = p.side === "short", Q = p.qty || p.size / p.avg;
  const pnl = short ? Q * (p.avg - price) : Q * (price - p.avg);
  const toLiq = (short ? p.liq - price : price - p.liq) / price * 100;
  const used = Math.min(1, Math.max(0, (short ? price - p.avg : p.avg - price) / Math.abs(p.avg - p.liq)));
  const equity = p.margin + pnl;
  const ratio = rate == null ? null : equity > 0 ? rate * Q * price / equity * 100 : 100;
  return { pnl, roi: pnl / entryMargin(p) * 100, toLiq, used, qty: Q, value: Q * (last || price), ratio };
}
function chartTips(days, p, price) {
  const short = p.side === "short", Q = p.qty || p.size / p.avg;
  if (!(Q > 0 && price > 0 && p.margin > 0)) return [];
  const cand = [{ key: "tp", price: p.avg + (short ? -1 : 1) * p.tp * entryMargin(p) / Q }];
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
  const cycles = [], log = [], alerts = [];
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
      if (state === 1 && armedAt === t) alerts.push(t);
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
  return { cycles, log, alerts, open, state: state === 1 ? "armed" : "wait", entry: state === 1 ? confH - L.off : null, confH, armedAt: state === 1 ? armedAt : null,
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

const ROBOT = {
  long: { conf: 1.625, entry: 1.01, cancel: 0.0125, sizes: [1, 1, 2, 4, 8], dca: [3.125, 4.375, 5.2, 5.7] },
  short: { conf: 1.6, entry: 0.992, cancel: 10, sizes: [1, 1, 2, 4], dca: [2, 3.5, 5.2] },
  tp: [4.6, 3.3, 1.3], last: 1.3, sl: 5.5, cool: 8 * 3600000, n: 48, ema: 200, near: 0.5,
};
const robotTp = days => ROBOT.tp[days >= 40 ? 2 : days >= 20 ? 1 : 0];
function robotOrders(side, a, n, days) {
  const L = side === "long", R = ROBOT[side], up = L ? 1 : -1, max = R.sizes.length;
  return { tp: a * (1 + up * robotTp(days) / 100), dca: n < max ? a * (1 - up * R.dca[n - 1] / 100) : null,
    tp5: L && n === max ? a * (1 + ROBOT.last / 100) : null,
    stop: (L ? n <= 2 || n === max || days >= 40 : n !== 3) ? a * (1 - up * ROBOT.sl / 100) : null };
}
function robotLadder(side, entries, days) {
  const R = ROBOT[side], rows = []; let u = 0, q = 0, price = entries[0];
  for (let i = 0; i < R.sizes.length; i++) {
    if (i < entries.length) price = entries[i]; else price = robotOrders(side, u / q, i, days || 0).dca;
    u += R.sizes[i]; q += R.sizes[i] / price;
    const a = u / q, o = robotOrders(side, a, i + 1, days || 0);
    rows.push({ k: i + 1, price, units: R.sizes[i], total: u, avg: a, tp: o.tp, stop: o.stop, done: i < entries.length });
  }
  return rows;
}
function robot(bars, from, opt) {
  const R = ROBOT, flips = opt.flips || null, step = bars.length > 1 ? bars[1].t - bars[0].t : 1800000;
  let allow = opt.allow || "both", fi = 0, side = null, tr = [], start = 0, loss = -1e18, reb = false, part = 0, orders = [], ema = null;
  let low = false, high = false, HH = 0, LL = 0, ok = false, fresh = [];
  const order = { long: null, short: null }, seen = { long: null, short: null }, cycles = [], log = [], hs = [], ls = [];
  const can = s => allow === "both" || allow === s, avg = () => tr.reduce((s, x) => s + x[1], 0) / tr.reduce((s, x) => s + x[1] / x[0], 0);
  const price = { long: x => x * R.long.entry, short: x => x * R.short.entry };
  const make = t => {
    if (!tr.length) return ["long", "short"].filter(s => order[s]).map(s => ["entry", price[s](order[s]), s]);
    const o = robotOrders(side, avg(), tr.length, (t - start) / 864e5);
    return ["tp", "dca", "tp5", "stop"].filter(k => o[k] != null).map(k => [k, o[k], side]);
  };
  const open = (t, p, s) => { side = s; tr = [[p, R[s].sizes[0]]]; fresh = [p]; start = t; order.long = order.short = null; reb = false; log.push({ t, kind: "entry", side: s, price: p }); };
  const close = (t, p, why) => {
    const g = side === "long" ? 1 : -1, pnl = tr.reduce((s, [x, u]) => s + g * u * (p / x - 1), 0) + part;
    cycles.push({ side, start, end: t, entries: fresh, n: tr.length, exit: p, pnl, why }); log.push({ t, kind: why, side, price: p });
    if (pnl < 0) loss = t;
    reb = side === "long" && why === "tp"; tr = []; side = null; part = 0; order.long = order.short = null;
  };
  for (const { t, o, h, l, c } of bars) {
    hs.push(h); ls.push(l); if (hs.length > R.n) { hs.shift(); ls.shift(); }
    ema = ema === null ? c : ema + 2 / (R.ema + 1) * (c - ema);
    let to = null;
    while (flips && fi < flips.length && flips[fi][0] <= t) to = flips[fi++][1];
    if (to && to !== allow) {
      allow = to;
      if (side && side !== to) close(t, o, "flip");
      order[to === "long" ? "short" : "long"] = null; if (to === "short") reb = false;
      orders = make(t);
    }
    if (t >= from && orders.length) {
      const path = Math.abs(o - l) < Math.abs(h - o) ? [o, l, h, c] : [o, h, l, c];
      for (let s = 0; s < 3; s++) {
        let a0 = path[s]; const b0 = path[s + 1], up = b0 >= a0;
        for (;;) {
          let hit = null;
          for (const x of orders) {
            const rising = x[2] === "long" ? x[0] === "tp" || x[0] === "tp5" : x[0] !== "tp";
            if (rising === up && (up ? a0 <= x[1] && x[1] <= b0 : b0 <= x[1] && x[1] <= a0) && (!hit || (up ? x[1] < hit[1] : x[1] > hit[1]))) hit = x;
          }
          if (!hit) break;
          const [kind, p, s2] = hit;
          if (kind === "entry") open(t, p, s2);
          else if (kind === "dca") { tr.push([p, R[side].sizes[tr.length]]); fresh.push(p); log.push({ t, kind, side, price: p }); }
          else if (kind === "tp5") { const [x, u] = tr.pop(); part += u * (p / x - 1); fresh = fresh.slice(0, -1); log.push({ t, kind, side, price: p }); }
          else close(t, p, kind);
          orders = tr.length ? make(t) : []; a0 = p;
        }
      }
    }
    HH = Math.max(...hs); LL = Math.min(...ls);
    if (l === LL) low = true;
    if (h === HH) { low = false; high = true; }
    if (l === LL) high = false;
    ok = c > ema;
    for (const s of ["long", "short"]) if (seen[s]) { const p = price[s](seen[s]); if (s === "long" ? l <= p : h >= p) seen[s] = null; }
    const conf = { long: low && h >= LL * (1 + R.long.conf / 100) && ok, short: high && l <= HH * (1 - R.short.conf / 100) };
    if (t + step < from) continue;
    if (conf.long && !seen.long && c > price.long(LL)) seen.long = LL;
    if (conf.short && !seen.short && c < price.short(HH)) seen.short = HH;
    if (!tr.length && reb && ok && can("long")) open(t, c, "long");
    if (!tr.length) {
      const cool = t - loss < R.cool;
      if (order.long && l < order.long * (1 - R.long.cancel / 100)) order.long = null;
      if (!order.long && can("long") && conf.long && !cool) order.long = LL;
      if (order.short && h > order.short + R.short.cancel) order.short = null;
      if (!order.short && can("short") && conf.short && !cool) order.short = HH;
    }
    orders = make(t);
  }
  const last = bars[bars.length - 1], at = (s, x) => x ? { base: x, entry: price[s](x), cancel: s === "long" ? x * (1 - R.long.cancel / 100) : x + R.short.cancel } : null;
  let trade = null;
  if (tr.length) {
    const a = avg(), u = tr.reduce((s, x) => s + x[1], 0), days = (last.t - start) / 864e5;
    trade = { side, n: tr.length, avg: a, units: u, part, since: start, days, entries: tr.map(x => x[0]), ...robotOrders(side, a, tr.length, days) };
  }
  return { cycles, log, trade, allow, ema, ok, low: LL, high: HH, lastLow: low, lastHigh: high, rebuy: reb && !tr.length,
    confirm: { long: LL * (1 + R.long.conf / 100), short: HH * (1 - R.short.conf / 100) },
    order: { long: at("long", order.long), short: at("short", order.short) }, signal: { long: at("long", seen.long), short: at("short", seen.short) },
    coolUntil: loss + R.cool > last.t + step ? loss + R.cool : null };
}
function robotShortView(r, price, near, base) {
  const v = { high: r.high, confirm: r.confirm.short }, o = r.trade, S = ROBOT.short;
  if (o) {
    const next = [["tp", o.tp], ["dca", o.dca], ["stop", o.stop]].filter(x => x[1] > 0)
      .map(([k, level]) => ({ k, level, dist: Math.abs(price - level) })).sort((a, b) => a.dist - b.dist)[0];
    const units = robotPnl(o, price);
    return { ...v, state: "trade", n: o.n, entries: o.entries, avg: o.avg, since: o.since, days: o.days, tp: o.tp, dca: o.dca,
      dcaMargin: o.dca ? S.sizes[o.n] * base : null, stop: o.stop, margin: o.units * base, pnl: units * base * LEVI_LEV,
      roi: units / o.units * LEVI_LEV * 100, next, near: next.dist <= near };
  }
  if (r.order.short) {
    const { entry, cancel } = r.order.short, dist = entry - price;
    return { ...v, state: dist <= near ? "near" : "armed", level: entry, cancel, dist };
  }
  if (r.coolUntil) return { ...v, state: "cool", until: r.coolUntil };
  if (r.lastHigh) return { ...v, state: "fall", level: v.confirm, dist: price - v.confirm,
    done: Math.max(0, Math.min(1, (r.high - price) / (r.high - v.confirm))) };
  return { ...v, state: "high", level: r.high, dist: r.high - price };
}
const robotPnl = (tr, price) => tr.part + (tr.side === "long" ? 1 : -1) * (tr.units / tr.avg * price - tr.units);

const SWITCH = { month: 5, days: 8, plus: 22, back: 500 };
function robotSwitch(days, back) {
  const c = days.map(d => d.c), n = days.length, sma = (i, k) => { let s = 0; for (let j = i - k + 1; j <= i; j++) s += c[j]; return s / k; };
  const gap = c.map((_, i) => i >= 29 ? (sma(i, 7) / sma(i, 30) - 1) * 100 : null), mean = xs => xs.reduce((s, x) => s + x, 0) / xs.length;
  const month = t => { const d = new Date(t); return d.getUTCFullYear() * 12 + d.getUTCMonth(); };
  const before = i => { const m = month(days[i].t) - 1, xs = gap.filter((g, j) => j < i && g !== null && month(days[j].t) === m); return xs.length ? mean(xs) : null; };
  if (n < 62) return null;
  let side = null, since = null, why = null, value = null; const events = [];
  for (let i = Math.max(60, n - (back || SWITCH.back)); i < n; i++) {
    let s = side, w = null, v = null;
    if (new Date(days[i].t).getUTCDate() === 1) { const m = before(i); if (m !== null && Math.abs(m) >= SWITCH.month) { s = m < 0 ? "short" : "long"; w = "month"; v = m; } }
    const a = mean(gap.slice(i - 30, i)); if (Math.abs(a) >= SWITCH.days) { const x = a < 0 ? "short" : "long"; if (x !== s) { w = "days"; v = a; } s = x; }
    const p = (c[i - 1] / sma(i - 1, 30) - 1) * 100; if (p >= SWITCH.plus) { if (s !== "long") { w = "plus"; v = p; } s = "long"; }
    if (s !== side) { side = s; since = days[i].t; why = w; value = v; events.push([since, s]); }
  }
  const i = n - 1;
  return { side: side || "short", decided: !!side, since, why, value, events, month: before(i), avg30: mean(gap.slice(i - 30, i)), gap: gap[i - 1],
    close: c[i - 1], sma30: sma(i - 1, 30), above: (c[i - 1] / sma(i - 1, 30) - 1) * 100, gaps: days.map((d, j) => ({ t: d.t, g: gap[j] })).slice(29, i) };
}

function tradeRow(c, side) {
  const sizes = (side === "short" ? L84 : LEVI).sizes, units = sizes.slice(0, c.entries.length).reduce((s, x) => s + x, 0);
  const low = side === "short" ? units * (1 - c.max / c.avg) : units * (c.min / c.avg - 1);
  return [c.start, c.end, c.entries.length, c.why, +c.pnl.toFixed(6), +Math.min(low, c.pnl, 0).toFixed(6)];
}
const NEED_KEEP = 0.005;
function accountNeed(bars, logs, after, realized) {
  const unit = LEVI_BASE * LEVI_LEV, yearOf = t => new Date(t + ilOffset(t) * 60000).getUTCFullYear();
  const newYear = y => Date.UTC(y + 1, 0, 1) - ilOffset(Date.UTC(y + 1, 0, 1)) * 60000;
  const books = Object.keys(logs).map(side => ({ dir: side === "short" ? -1 : 1, sizes: (side === "short" ? L84 : LEVI).sizes, log: logs[side], i: 0, tr: [] }));
  const need = new Map(), first = after == null ? -Infinity : after;
  let year = null, ends = 0, closed = 0;
  const gain = (b, p) => b.tr.reduce((s, [pr, u]) => s + b.dir * u * (p / pr - 1), 0);
  const all = f => books.reduce((s, b) => s + f(b), 0), units = b => b.tr.reduce((s, x) => s + x[1], 0);
  const mark = x => need.set(year, Math.max(need.get(year) || 0, x * unit));
  const margin = p => mark(all(units) / LEVI_LEV - closed - all(b => gain(b, p)));
  for (const { t, o, h, l } of bars) {
    const live = t > first;
    if (live && year === null) { year = yearOf(after == null ? t : after); ends = newYear(year); closed = (realized || 0) / unit; }
    if (live && t >= ends) { year = yearOf(t); ends = newYear(year); closed = 0; if (all(units)) margin(o); }
    const fills = [];
    for (const b of books) while (b.i < b.log.length && b.log[b.i].t <= t) fills.push([b, b.log[b.i++]]);
    for (const [b, e] of fills) {
      if (e.kind === "entry" || e.kind === "dca") { b.tr.push([e.price, b.sizes[b.tr.length]]); if (live) margin(e.price); continue; }
      const out = e.kind === "tp5" ? b.tr.splice(-1) : b.tr.splice(0);
      closed += out.reduce((s, [pr, u]) => s + b.dir * u * (e.price / pr - 1), 0);
    }
    if (live && all(units)) for (const p of [l, h]) mark(NEED_KEEP * all(b => units(b) + b.dir * gain(b, p)) - closed - all(b => gain(b, p)));
  }
  return [...need].map(([y, x]) => [y, Math.round(x)]);
}
function profitHistory(data, live, which) {
  const unit = LEVI_BASE * LEVI_LEV, trades = [];
  for (const side of which === "both" ? ["long", "short"] : [which]) {
    const extra = live ? live[side].filter(c => c.end > data.until).map(c => tradeRow(c, side)) : [];
    for (const [start, end, n, why, pnl, low] of [...data[side], ...extra]) trades.push({ side, start, end, n, why, pnl: pnl * unit, low: low * unit });
  }
  trades.sort((a, b) => a.end - b.end || a.start - b.start);
  const years = new Map();
  let total = 0, peak = 0, peakAt = data.from, drop = 0, dropFrom = null, dropAt = null, won = 0;
  for (const x of trades) {
    if (total + x.low - peak < drop) { drop = total + x.low - peak; dropFrom = peakAt; dropAt = x.end; }
    total += x.pnl; x.total = total;
    if (total > peak) { peak = total; peakAt = x.end; }
    if (total - peak < drop) { drop = total - peak; dropFrom = peakAt; dropAt = x.end; }
    if (x.pnl > 0) won++;
    const y = new Date(x.end + ilOffset(x.end) * 60000).getUTCFullYear(), v = years.get(y) || { year: y, pnl: 0, count: 0, won: 0 };
    v.pnl += x.pnl; v.count++; if (x.pnl > 0) v.won++; years.set(y, v);
  }
  for (const src of [data.need, live && live.need]) for (const [y, x] of (src && src[which]) || []) {
    const v = years.get(y) || { year: y, pnl: 0, count: 0, won: 0 };
    v.need = Math.max(v.need || 0, x); years.set(y, v);
  }
  return { trades, total, count: trades.length, won, years: [...years.values()].sort((a, b) => a.year - b.year), drop, dropFrom, dropAt,
    worst: trades.reduce((m, x) => Math.min(m, x.pnl), 0), stale: !!live && live.from > data.until };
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

function openTrades(long, short) {
  return [["long", long], ["short", short]].filter(([, v]) => v && v.state === "trade")
    .map(([side, v]) => ({ side, n: v.n, avg: v.avg, since: v.since, tp: v.tp, stop: v.stop || null, pnl: v.pnl }));
}

function shortDuringLong(long, short) {
  if (!long || !short || long.state !== "trade") return null;
  if (short.state === "armed" || short.state === "near") return { kind: "order", level: short.level, dist: short.dist };
  return short.state === "trade" ? { kind: "trade", level: short.avg, dist: null } : null;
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
