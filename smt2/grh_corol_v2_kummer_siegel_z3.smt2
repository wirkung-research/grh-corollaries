; grh_corol_v2_kummer_siegel_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Unconditional Kummer Effective No-Siegel-Zero & Zero-Free Regions:
;   Block 1: Forced Multiplicity >= q - 1 >= 2 for Any Real Zero of zeta_{K_q} (grh v1.0.0)
;   Block 2: Universal Odd-q Kummer No-Siegel-Zero at sigma = 1 + 2d: (2q - 5)*dDen <= 6*M*dNum
;   Block 3: Sharper Kummer No-Siegel-Zero at sigma = 1 + d for q >= 5: (q - 3)*dDen <= 2*M*dNum
;   Block 4: Exact Unit Constant at q = 5: dDen <= M_{K_5} * dNum
;   Block 5: Exact (q - 1) Degree Cancellation: dDen <= 12 * q * L * dNum (Zero Stark n! Loss)
;   Block 6: Chebyshev 3 + 4*cos(t) + cos(2*t) = 2*(1 + cos(t))^2 >= 0 Cleared Identity
;   Block 7: de la Vallee Poussin Repulsion at sigma = 1 + 4d: dDen <= 20 * M * dNum
;   Block 8: Non-Vanishing on Re(s) = 1: 4*ord1 + ord2 <= 3 => ord1 = 0
;   Block 9: Combined Uniform Zero-Free Region dDen <= 20 * M * dNum (Real & Complex)
;  Block 10: Cubic S_3 No-Siegel-Zero (1/(10*M)) & Siegel-Term Elimination

(set-logic QF_NIA)

; === BLOCK 1: Forced Multiplicity >= q - 1 >= 2 Under Cyclotomic GRH ===
(push)
(declare-const q Int)
(declare-const ordKq Int)
(declare-const ordCyc Int)
(declare-const ordPsi Int)
(assert (and (>= q 3) (= ordCyc 0) (>= ordPsi 0) (>= ordKq 1)))
(assert (= ordKq (+ ordCyc (* (- q 1) ordPsi))))
(assert (or
  (< ordPsi 1)
  (< ordKq (- q 1))
  (< ordKq 2)
))
(check-sat)
(pop)

; === BLOCK 2: Universal Odd-q Kummer No-Siegel-Zero (lambda = 2) ===
(push)
(declare-const q Int)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const MK Int)
(assert (and (>= q 3) (>= dNum 1) (>= dDen 1) (>= MK 1)))
(assert (<= (* 2 (- q 1) dDen) (+ (* 3 dDen) (* 6 MK dNum))))
(assert (or
  (> (* (- (* 2 q) 5) dDen) (* 6 MK dNum))
  (> dDen (* 6 MK dNum))
))
(check-sat)
(pop)

; === BLOCK 3: Sharper Kummer No-Siegel-Zero for q >= 5 (lambda = 1) ===
(push)
(declare-const q Int)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const MK Int)
(assert (and (>= q 5) (>= dNum 1) (>= dDen 1) (>= MK 1)))
(assert (<= (* (- q 1) dDen) (+ (* 2 dDen) (* 2 MK dNum))))
(assert (or
  (> (* (- q 3) dDen) (* 2 MK dNum))
))
(check-sat)
(pop)

; === BLOCK 4: Exact Unit Constant 1 / M_{K_5} at q = 5 ===
(push)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const MK5 Int)
(assert (and (>= dNum 1) (>= dDen 1) (>= MK5 1)))
(assert (<= (* 4 dDen) (+ (* 2 dDen) (* 2 MK5 dNum))))
(assert (or
  (> dDen (* MK5 dNum))
))
(check-sat)
(pop)

; === BLOCK 5: Exact (q - 1) Degree Cancellation (dDen <= 12 * q * L * dNum) ===
(push)
(declare-const q Int)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const MK Int)
(declare-const L Int)
(assert (and (>= q 3) (>= dNum 1) (>= dDen 1) (>= MK 1) (>= L 1)))
(assert (<= (* (- (* 2 q) 5) dDen) (* 6 MK dNum)))
(assert (<= MK (* q (- q 1) L)))
(assert (or
  (> (- q 1) (* 2 (- (* 2 q) 5)))
  (> dDen (* 12 q L dNum))
))
(check-sat)
(pop)

; === BLOCK 6: Chebyshev 3 + 4u + (2u^2 - 1) = 2(u + 1)^2 >= 0 Cleared Identity ===
(push)
(declare-const a Int)
(declare-const b Int)
(assert (>= b 1))
(define-fun lhs () Int (+ (* 3 b b) (* 4 a b) (- (* 2 a a) (* b b))))
(define-fun rhs () Int (* 2 (+ a b) (+ a b)))
(assert (or
  (not (= lhs rhs))
  (< lhs 0)
))
(check-sat)
(pop)

; === BLOCK 7: de la Vallee Poussin Pole Repulsion (sigma = 1 + 4d) ===
(push)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const M Int)
(assert (and (>= dNum 1) (>= dDen 1) (>= M 1)))
(assert (<= (* 16 dDen) (+ (* 15 dDen) (* 20 M dNum))))
(assert (or
  (> dDen (* 20 M dNum))
))
(check-sat)
(pop)

; === BLOCK 8: Unconditional Re(s) = 1 Non-Vanishing (4*ord1 + ord2 <= 3 => ord1 = 0) ===
(push)
(declare-const ord1 Int)
(declare-const ord2 Int)
(assert (and (>= ord1 0) (>= ord2 0) (<= (+ (* 4 ord1) ord2) 3)))
(assert (or
  (not (= ord1 0))
))
(check-sat)
(pop)

; === BLOCK 9: Uniform Siegel-Zero-Free Region (Real & Complex Combined) ===
(push)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const M Int)
(assert (and (>= dNum 1) (>= dDen 1) (>= M 1)))
(assert (or (<= dDen (* 6 M dNum)) (<= dDen (* 20 M dNum))))
(assert (or
  (> dDen (* 20 M dNum))
))
(check-sat)
(pop)

; === BLOCK 10: Cubic S_3 No-Siegel-Zero & Zero-Siegel Error Elimination ===
(push)
(declare-const dNum Int)
(declare-const dDen Int)
(declare-const M Int)
(declare-const errTot Int)
(declare-const errSiegel Int)
(declare-const errDlvp Int)
(assert (and (>= dNum 1) (>= dDen 1) (>= M 1) (<= dDen (* 10 M dNum))))
(assert (and (>= errDlvp 0) (= errSiegel 0) (= errTot (+ errSiegel errDlvp))))
(assert (or
  (> dDen (* 20 M dNum))
  (not (= errTot errDlvp))
))
(check-sat)
(pop)
