// Versys viewer, part 2: how the machine moves. All lengths in millimetres, angles in radians.
'use strict';
const FA = [1520, 0, 286], RA = [0, 0, 300], U = v3.norm([-.5095, 0, 1]), FW = v3.norm([1, 0, .5095]), HS = v3.mad(FA, FW, -40), PV = [586, 0, 403], SA = [694, -8, 604], SB = [398, -8, 536], CS = [660, 118, 405];
const T21 = 21 * RAD, CR = [882, 0, 392], EA = [sin(T21), 0, cos(T21)], EB = [cos(T21), 0, -sin(T21)], EE = (b, y, a) => [CR[0] + EB[0] * b + EA[0] * a, y, CR[2] + EB[2] * b + EA[2] * a];
const CYL = [124.5, 41.5, -41.5, -124.5], THR = 28, RODL = 107, PHC = [0, PI, PI, 0], LOBE = [0, 180, 540, 360], PEAK = { I: 468, E: 252 }, VAL = 14 * RAD, INS = [735, 0, 395], OUS = [660, 0, 405], BALC = [958, 0, 356], GEAR = [[13, 35], [20, 39], [17, 26], [23, 30], [22, 25], [24, 23]], PRIM = 51 / 83, FINAL = 43 / 15, WHEELC = 1.979;
const RATIO = [35 / 13, 39 / 20, 26 / 17, 30 / 23, 25 / 22, 23 / 24], DM = [1206, 0, 1171], DN = v3.norm([-.9, 0, .42]), DV = v3.norm([.42, 0, .9]), Y = [0, 1, 0], X = [1, 0, 0], Z = [0, 0, 1], SCR = v3.norm([-.57, 0, .82]), NEEDLE0 = -181 * RAD, NEEDLE1 = -13.2 * RAD, FANX = [.959, 0, -.2836];
const { T, R, S, mul: MM, ap: AP } = M34;
const wrap = (x, m) => ((x + m / 2) % m + m) % m - m / 2;
const kmh = (rpm, g) => g ? rpm / (83 / 51 * RATIO[g - 1] * FINAL) * WHEELC * 60 / 1000 : 0;
const lift = (deg, i, k) => { const d = wrap(deg - LOBE[i] - PEAK[k], 720) / 2 * RAD; return abs(d) < 1.08 ? 8.4 * pow(cos(d / 1.08 * PI / 2), 1.7) : 0; };
// closed chain around circles listed clockwise in the x-z plane
function belt(C) { const n = C.length, Q = [], N = C.map((a, i) => { const b = C[(i + 1) % n], dx = b[0] - a[0], dz = b[1] - a[1], L = hypot(dx, dz), k = (a[2] - b[2]) / L, h = sqrt(1 - k * k), ux = dx / L, uz = dz / L; return [ux * k - uz * h, uz * k + ux * h, L * h]; }); let s = 0; for (let i = 0; i < n; i++) { const a = C[i], b = C[(i + 1) % n], q = N[i], w = N[(i + 1) % n]; Q.push({ s, l: q[2], x: a[0] + q[0] * a[2], z: a[1] + q[1] * a[2], dx: q[1], dz: -q[0] }); s += q[2]; const a0 = atan2(q[1], q[0]); let a1 = atan2(w[1], w[0]); while (a1 > a0) a1 -= TAU; const l = (a0 - a1) * b[2]; Q.push({ s, l, c: b, a0 }); s += l; } return { S: Q, len: s }; }
function onBelt(B, s) { s = ((s % B.len) + B.len) % B.len; const S = B.S; for (let i = 0; i < S.length; i++) { const q = S[i]; if (s <= q.s + q.l || i === S.length - 1) { const t = s - q.s; if (q.c) { const a = q.a0 - t / q.c[2]; return [q.c[0] + q.c[2] * cos(a), q.c[1] + q.c[2] * sin(a)]; } return [q.x + q.dx * t, q.z + q.dz * t]; } } }

class Machine {
  constructor(meta) {
    this.m = meta; this.P = meta.parts; this.J = {}; this.k = { steer: 0, cf: 0, cr: 0, lean: 0, th: 0, inA: 0, outA: 0, wheel: 0, gear: 1, clutch: 1, fan: 0, rpm: 0, screen: 0, E: 0, ord: 0, lift: 0, x: 0 };
    // unscrewing distance and a delay for every part
    this.fast = this.P.map(p => ({ ...p, len: p.k === 1 ? (p.h === 3 ? 14 : 26) + p.s * 2.2 : 0 }));
    const D = meta.chains.find(c => c.y > 0); this.dc = D;
  }
  joints() {
    const k = this.k, J = this.J; J[''] = M34.I; J.screen = T(SCR[0] * k.screen, 0, SCR[2] * k.screen);
    J.steer = R(U, k.steer, HS); J.forkL = MM(J.steer, T(U[0] * k.cf, 0, U[2] * k.cf)); J.wf = MM(J.forkL, R(Y, k.wheel * 1.05, FA));
    const sa = Math.asin(k.cr / 595); J.swing = R(Y, sa, PV); J.wr = MM(J.swing, R(Y, k.wheel, RA)); this.ra = AP(J.swing, RA); this.fa = v3.mad(FA, U, k.cf);
    { const e = AP(J.swing, SB), d0 = v3.sub(SB, SA), d1 = v3.sub(e, SA), L0 = v3.len(d0), L1 = v3.len(d1), a = atan2(d0[2], d0[0]) - atan2(d1[2], d1[0]), d = v3.norm(d0); J.shock = R(Y, a, SA); J.shockB = MM(J.shock, T(d[0] * (L1 - L0), 0, d[2] * (L1 - L0))); J.shockS = MM(J.shock, S(d, (L1 - 168) / (L0 - 168), v3.mad(SA, d, 106))); this.shockLen = L1 - L0; }
    const th = k.th, deg = th / RAD; J.crank = R(Y, th, CR); this.crown = [];
    for (let i = 0; i < 4; i++) { const p = th + PHC[i], b = THR * sin(p), a = THR * cos(p), z0 = i === 1 || i === 2 ? -THR : THR, h = a + sqrt(RODL * RODL - b * b), an = atan2(-b, h - a); const p0 = EE(0, 0, z0), p1 = EE(b, 0, a); J['rod' + i] = MM(T(p1[0] - p0[0], 0, p1[2] - p0[2]), R(Y, an, p0)); const dh = h - (z0 + RODL); J['pis' + i] = T(EA[0] * dh, 0, EA[2] * dh); const top = h + 24.6; this.crown[i] = top; const o = EE(0, CYL[i], 160), q = max(1, 168 - top) / 100; J['gas' + i] = MM(T(EA[0] * (top - 160), 0, EA[2] * (top - 160)), S(EA, q, o));
      for (const w of ['I', 'E']) { const s = w === 'I' ? -1 : 1, l = lift(deg, i, w), u = [EB[0] * s * sin(VAL) + EA[0] * cos(VAL), 0, EB[2] * s * sin(VAL) + EA[2] * cos(VAL)]; J['v' + i + w] = T(-u[0] * l, 0, -u[2] * l); const c = EE(s * 17, CYL[i], 171); J['vs' + i + w] = S(u, (42 - l) / 42, v3.mad(c, u, 56)); } }
    J.camI = R(Y, th / 2, EE(-47, 0, 287)); J.camE = R(Y, th / 2, EE(47, 0, 287)); J.bal = R(Y, -2 * th, BALC); J.clu = R(Y, k.inA, INS); J.in = J.clu; J.out = R(Y, k.outA, OUS);
    for (let i = 0; i < 4; i++) J['go' + i] = R(Y, -k.inA * GEAR[i][0] / GEAR[i][1], OUS); for (const i of [4, 5]) J['gi' + i] = R(Y, -k.outA * GEAR[i][1] / GEAR[i][0], INS);
    J.needle = R(DN, this.needleAngle(k.rpm), v3.add(DM, [0, 52, 0])); J.fanL = R(FANX, k.fan, [1133.5, 84, 665.4]); J.fanR = R(FANX, k.fan, [1133.5, -84, 665.4]);
    return J;
  }
  needleAngle(rpm) { return NEEDLE0 + rpm / 1000 * NEEDLE1; }
  // wheels stay on the ground: pitch and drop the body, then lean about the tyre crowns
  ground() { const k = this.k, f = this.fa, r = this.ra, dx = f[0] - r[0], dz = f[2] - r[2], L = hypot(dx, dz), psi = atan2(dz, dx) - Math.asin(-14 / L); let G = R(Y, psi, r); const q = AP(G, r); G = MM(T(-q[0] + k.x, 0, 300 - q[2]), G); if (k.lean) G = MM(R(X, k.lean, [0, 0, 62]), G); if (k.lift) G = MM(T(0, 0, k.lift), G); return G; }
  // 0..1 progress of one part inside the global exploded amount
  prog(p, E) { const w = .42, s = clamp(p.ph, 0, 1) / .8 * (1 - w); return smoother((E - s) / w); }
}
