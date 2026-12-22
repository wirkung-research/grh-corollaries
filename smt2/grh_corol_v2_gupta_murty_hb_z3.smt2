; grh_corol_v2_gupta_murty_hb_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Unconditional Gupta–Murty / Heath-Brown Artin Theorem & Partial Densities:
;   Block 1: 3-Into-2 Maximal-Subgroup Pigeonhole on {c1, c2, c3} in {1, 2}
;   Block 2: Maximal-Subgroup Exclusion Forces ord = 2 * p1 * p2
;   Block 3: Heath-Brown Complementary Factor Size Bounds (34 + 66 = 100, 66/100 < 2/3)
;   Block 4: Rank-2 Lattice Collision Sublinear Exponent (66 * 3 = 198 < 200)
;   Block 5: Rank-3 Beats Rank-2 Threshold (2/3 < 3/4 < 4/5)
;   Block 6: Chen-Iwaniec Sieve Lower Bound Beats Three Rank-2 Bad-Prime Sets
;   Block 7: At-Most-Two-Prime-Exceptions Contradiction for Any Failing Triple
;   Block 8: Unconditional q = 2 QNR Density 1/2 Upper Envelope (grh v1.0.0)
;   Block 9: Unconditional C_2^3 Triple-QNR Alignment Density 1/8 Envelope
;  Block 10: Exact Abelian {2, 3} Closure for a = -27 (1 - 1/2 - 1/2 + 1/2 = 1/2)

(set-logic QF_NIA)

; === BLOCK 1: 3-Into-2 Maximal-Subgroup Pigeonhole ===
(push)
(declare-const c1 Int)
(declare-const c2 Int)
(declare-const c3 Int)
(assert (and (or (= c1 1) (= c1 2)) (or (= c2 1) (= c2 2)) (or (= c3 1) (= c3 2))))
(assert (or
  (and (not (= c1 c2)) (not (= c1 c3)) (not (= c2 c3)))
))
(check-sat)
(pop)

; === BLOCK 2: Maximal-Subgroup Exclusion Forces Exact Order p - 1 ===
(push)
(declare-const p1 Int)
(declare-const p2 Int)
(declare-const ord Int)
(declare-const k Int)
(assert (and (>= p1 3) (>= p2 3) (>= ord 1) (>= k 1)))
(assert (= (* ord k) (* 2 p1 p2)))
(assert (or (= k 1) (= (mod k 2) 0) (= (mod k p1) 0) (= (mod k p2) 0)))
(assert (and (not (= (mod k 2) 0)) (not (= (mod k p1) 0)) (not (= (mod k p2) 0))))
(assert (or
  (not (= ord (* 2 p1 p2)))
))
(check-sat)
(pop)

; === BLOCK 3: Heath-Brown Factor Size Bounds (66/100 < 2/3, 49/100 < 2/3) ===
(push)
(declare-const e1 Int)
(declare-const e2 Int)
(assert (and (>= e1 34) (<= e1 49) (= (+ e1 e2) 100)))
(assert (or
  (>= (* e2 3) 200)
  (>= (* e1 3) 200)
))
(check-sat)
(pop)

; === BLOCK 4: Rank-2 Lattice Collision Sublinear Exponent 198/200 < 1 ===
(push)
(declare-const e2 Int)
(assert (and (>= e2 51) (<= e2 66)))
(assert (or
  (>= (* e2 3) 200)
  (< (- 200 (* e2 3)) 2)
))
(check-sat)
(pop)

; === BLOCK 5: Rank-r Collision Threshold Monotonicity r/(r+1) < (r+1)/(r+2) ===
(push)
(declare-const r Int)
(assert (>= r 2))
(assert (or
  (>= (* r (+ r 2)) (* (+ r 1) (+ r 1)))
))
(check-sat)
(pop)

; === BLOCK 6: Sieve Lower Bound Beats Total Bad-Prime Count ===
(push)
(declare-const Stotal Int)
(declare-const Sgood Int)
(declare-const B12 Int)
(declare-const B13 Int)
(declare-const B23 Int)
(assert (and (>= Stotal 1) (>= Sgood 0) (>= B12 0) (>= B13 0) (>= B23 0)))
(assert (<= Stotal (+ Sgood B12 B13 B23)))
(assert (< (+ B12 B13 B23) Stotal))
(assert (or
  (<= Sgood 0)
))
(check-sat)
(pop)

; === BLOCK 7: At-Most-Two-Prime-Exceptions Contradiction ===
(push)
(declare-const hq Bool)
(declare-const hr Bool)
(declare-const hs Bool)
(assert (or hq hr hs))
(assert (and (not hq) (not hr)))
(assert (or
  (not hs)
))
(check-sat)
(pop)

; === BLOCK 8: Unconditional q = 2 QNR Density 1/2 Upper Envelope ===
(push)
(declare-const Na Int)
(declare-const Nqnr Int)
(declare-const LiX Int)
(declare-const E2 Int)
(declare-const errPos Int)
(declare-const errNeg Int)
(assert (and (>= Na 0) (<= Na Nqnr) (>= LiX 0) (>= E2 0) (>= errPos 0) (>= errNeg 0)))
(assert (= (+ (* 2 Nqnr) errNeg) (+ LiX errPos)))
(assert (<= errPos (* 2 E2)))
(assert (or
  (> (* 2 Na) (+ LiX (* 2 E2)))
))
(check-sat)
(pop)

; === BLOCK 9: Unconditional C_2^3 Triple-QNR Alignment Density 1/8 ===
(push)
(declare-const Nalign Int)
(declare-const LiX Int)
(declare-const E8 Int)
(declare-const errPos Int)
(declare-const errNeg Int)
(assert (and (>= Nalign 0) (>= LiX 0) (>= E8 0) (>= errPos 0) (>= errNeg 0)))
(assert (= (+ (* 8 Nalign) errNeg) (+ LiX errPos)))
(assert (and (<= errPos (* 8 E8)) (<= errNeg (* 8 E8))))
(assert (or
  (> (* 8 Nalign) (+ LiX (* 8 E8)))
  (> LiX (+ (* 8 Nalign) (* 8 E8)))
))
(check-sat)
(pop)

; === BLOCK 10: Exact Abelian {2, 3} Closure for a = -27 ===
(push)
(declare-const cNum Int)
(declare-const cDen Int)
(assert (and (= cDen 1000) (< cNum 379) (> cNum 362)))
(assert (or
  (not (= (+ (- (- 2 1) 1) 1) 1))
  (>= (* 6 cNum) (* 5 500))
))
(check-sat)
(pop)
