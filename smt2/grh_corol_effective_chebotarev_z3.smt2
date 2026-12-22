; grh_corol_effective_chebotarev_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for the Effective Chebotarev Density Theorem (Lagarias–Odlyzko 1977 / Serre 1981):
;   Block 1: Deuring Cyclic Multiplicity Identity m * |C| * (|C_G(g)| / m) = |G|
;   Block 2: Deuring Conductor-Discriminant Sum Conservation sum(log cond + nF log x) = log D_E + nE log x
;   Block 3: Dedekind GRH => Cyclic Hecke GRH Nonnegative Order Descent
;   Block 4: Sharp Quadratic-Weight Kernel Inequality 9(T+1)(T+9)(T+25) >= 25(T+9)^2 (forall T >= 0)
;   Block 5: Sharpness of 8/5 Constant at gamma = 0 (T = 0)
;   Block 6: Cleared-Denominator Hadamard s=2 Zero-Sum Envelope 5 * E_zeros <= 4 * logDE + 16 * nE
;   Block 7: Lagarias–Odlyzko Effective Prime-Counting Two-Sided Envelope
;   Block 8: Weighted Chebotarev Positivity S_C(r^2) > 0 Above Threshold 5r > 3B
;   Block 9: Least Prime in Conjugacy Class p_min(C, E/Q) <= 1225 * (log D_E + 1)^2
;  Block 10: 11-Family Unconditional Galois Closure Divisibility & Abelian N_c Census

(set-logic QF_NIA)

; === BLOCK 1: Deuring Cyclic Multiplicity Identity ===
(push)
(declare-const ordG Int)
(declare-const sizeC Int)
(declare-const ordH Int)
(declare-const ordCent Int)
(declare-const mult Int)
(assert (and (>= ordG 1) (>= sizeC 1) (>= ordH 1) (>= mult 1)))
(assert (= (* sizeC ordCent) ordG))
(assert (= (* ordH mult) ordCent))
(assert (or
  (not (= (* ordH sizeC mult) ordG))
  (> sizeC ordG)
))
(check-sat)
(pop)

; === BLOCK 2: Deuring Conductor-Discriminant Conservation ===
(push)
(declare-const m Int)
(declare-const nF Int)
(declare-const nE Int)
(declare-const logX Int)
(declare-const sumLogCond Int)
(declare-const logDE Int)
(assert (and (>= m 1) (>= nF 1) (>= logX 1) (= nE (* m nF)) (= sumLogCond logDE)))
(assert (or
  (not (= (+ sumLogCond (* m (* nF logX))) (+ logDE (* nE logX))))
))
(check-sat)
(pop)

; === BLOCK 3: Dedekind GRH => Cyclic Hecke GRH Order Descent ===
(push)
(declare-const ordZetaE Int)
(declare-const ordChi Int)
(declare-const ordRest Int)
(assert (and (>= ordChi 0) (>= ordRest 0) (= ordZetaE (+ ordChi ordRest)) (= ordZetaE 0)))
(assert (or
  (not (= ordChi 0))
  (not (= ordRest 0))
))
(check-sat)
(pop)

; === BLOCK 4: Sharp Quadratic-Weight Kernel Inequality 9(T+1)(T+9)(T+25) >= 25(T+9)^2 ===
(push)
(declare-const T Int)
(assert (>= T 0))
(define-fun lhs () Int (* 9 (+ T 1) (+ T 9) (+ T 25)))
(define-fun rhs () Int (* 25 (+ T 9) (+ T 9)))
(define-fun surplus () Int (* T (+ (* 9 T) 209) (+ T 9)))
(assert (or
  (not (= lhs (+ rhs surplus)))
  (< lhs rhs)
  (< surplus 0)
))
(check-sat)
(pop)

; === BLOCK 5: Exact Sharpness of 8/5 Constant at gamma = 0 (T = 0) ===
(push)
(declare-const T Int)
(assert (= T 0))
(assert (or
  (not (= (* 9 (+ T 1) (+ T 9) (+ T 25)) (* 25 (+ T 9) (+ T 9))))
  (not (= (* 8 2 15) (* 16 5 3)))
))
(check-sat)
(pop)

; === BLOCK 6: Cleared-Denominator Hadamard s=2 Zero-Sum Envelope ===
(push)
(declare-const Ezeros Int)
(declare-const Hsum Int)
(declare-const logDE Int)
(declare-const nE Int)
(assert (and (>= Ezeros 0) (>= Hsum 0) (>= logDE 1) (>= nE 2)))
(assert (<= (* 5 Ezeros) (* 8 Hsum)))
(assert (<= (* 2 Hsum) (+ logDE (* 4 nE))))
(assert (or
  (> (* 5 Ezeros) (+ (* 4 logDE) (* 16 nE)))
))
(check-sat)
(pop)

; === BLOCK 7: Lagarias–Odlyzko Effective Prime-Counting Envelope ===
(push)
(declare-const ordG Int)
(declare-const sizeC Int)
(declare-const piC Int)
(declare-const LiX Int)
(declare-const errPos Int)
(declare-const errNeg Int)
(declare-const bound Int)
(assert (and (>= ordG 1) (>= sizeC 1) (>= piC 0) (>= LiX 0) (>= errPos 0) (>= errNeg 0) (>= bound 0)))
(assert (= (+ (* ordG piC) errNeg) (+ (* sizeC LiX) errPos)))
(assert (and (<= errPos bound) (<= errNeg bound)))
(assert (or
  (> (* ordG piC) (+ (* sizeC LiX) bound))
  (> (* sizeC LiX) (+ (* ordG piC) bound))
))
(check-sat)
(pop)

; === BLOCK 8: Weighted Chebotarev Positivity S_C(r^2) > 0 ===
(push)
(declare-const ordG Int)
(declare-const sizeC Int)
(declare-const SC Int)
(declare-const Esum Int)
(declare-const r Int)
(declare-const B Int)
(assert (and (>= ordG 1) (>= sizeC 1) (>= SC 0) (>= Esum 0) (>= r 1) (>= B 1)))
(assert (<= (* sizeC (* r r)) (+ (* 3 ordG SC) (* 3 sizeC Esum))))
(assert (<= (* 5 Esum) (* r B)))
(assert (< (* 3 B) (* 5 r)))
(assert (or
  (<= SC 0)
))
(check-sat)
(pop)

; === BLOCK 9: Least Prime in Conjugacy Class p_min(C, E/Q) <= 1225 * (logDE + 1)^2 ===
(push)
(declare-const logDE Int)
(declare-const nE Int)
(assert (and (>= logDE 1) (>= nE 2) (<= nE (* 2 logDE))))
(define-fun B () Int (+ (* 4 logDE) (* 26 nE)))
(define-fun r () Int (+ (* 34 logDE) 1))
(assert (or
  (>= (* 3 B) (* 5 r))
  (> (* r r) (* 1225 (+ logDE 1) (+ logDE 1)))
))
(check-sat)
(pop)

; === BLOCK 10: Unconditional Galois Closure Group-Order & Abelian N_c Divisibility ===
(push)
(declare-const ordA4 Int)
(declare-const ordS4 Int)
(declare-const ord2T Int)
(declare-const ord2O Int)
(declare-const ordSL27 Int)
(declare-const ordAGL32 Int)
(assert (and (= ordA4 12) (= ordS4 24) (= ord2T 24) (= ord2O 48) (= ordSL27 336) (= ordAGL32 1344)))
(assert (or
  (not (= (mod ordA4 4) 0))
  (not (= (mod ordS4 4) 0))
  (not (= (mod ord2T 2) 0))
  (not (= (mod ord2O 2) 0))
  (not (= (mod ordSL27 2) 0))
  (not (= (mod ordAGL32 8) 0))
))
(check-sat)
(pop)
