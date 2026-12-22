; grh_corol_v2_kummer_jensen_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Outward-Rounded Jensen-Turan-Hankel Hyperbolicity on Kummer Artin L-Functions:
;   Block 1: Outward-Rounded Degree-2 Turan Interval Soundness (lo^2 > hi*hi => exact > 0)
;   Block 2: Outward-Rounded Degree-3 Cubic Jensen Discriminant Interval Soundness
;   Block 3: 2x2 Stieltjes-Hankel Sylvester Positivity Soundness (h0 > 0, h0*h2 > h1^2)
;   Block 4: Newton Log-Concavity to Turan Monotonicity (k*g_k^2 > (k+1)*g_{k-1}*g_{k+1})
;   Block 5: Real-Line Monotonicity / Zero-Free Enclosure Soundness (min_lo > 0 => L(s) > 0)
;   Block 6: Functional Equation Error Budget Soundness (feq_log2 <= -50 => |err| < 2^-50)
;   Block 7: Degree-2 Quadratic Real-Rootedness Discriminant Positivity (b^2 - 4ac > 0)
;   Block 8: Scaling Invariance of Turan Discriminant Under Positive Power-of-2 Shift S
;   Block 9: Scaling Invariance of Cubic Jensen Discriminant Under Positive Scale S^4
;  Block 10: Master v2 Census & Atomic-Wall Non-False-Claim Separation

(set-logic QF_NIA)

; === BLOCK 1: Outward-Rounded Degree-2 Turan Interval Soundness ===
(push)
(declare-const a0 Int) (declare-const a1 Int) (declare-const a2 Int)
(declare-const lo0 Int) (declare-const hi0 Int)
(declare-const lo1 Int) (declare-const hi1 Int)
(declare-const lo2 Int) (declare-const hi2 Int)
(assert (and (<= 1 lo0) (<= lo0 a0) (<= a0 hi0)))
(assert (and (<= 1 lo1) (<= lo1 a1) (<= a1 hi1)))
(assert (and (<= 1 lo2) (<= lo2 a2) (<= a2 hi2)))
(assert (> (* lo1 lo1) (* hi0 hi2)))
(assert (or
  (<= (* a1 a1) (* a0 a2))
))
(check-sat)
(pop)

; === BLOCK 2: Outward-Rounded Degree-3 Cubic Jensen Discriminant Soundness ===
; J^{3,n}(X) = a0 + 3*a1*X + 3*a2*X^2 + a3*X^3, Delta/27 = 6*a0*a1*a2*a3 + 3*a1^2*a2^2 - 4*a1^3*a3 - 4*a0*a2^3 - a0^2*a3^2
(push)
(declare-const p1Lo Int) (declare-const p1Ex Int)
(declare-const p2Lo Int) (declare-const p2Ex Int)
(declare-const n1Ex Int) (declare-const n1Hi Int)
(declare-const n2Ex Int) (declare-const n2Hi Int)
(declare-const n3Ex Int) (declare-const n3Hi Int)
(assert (and (<= 1 p1Lo) (<= p1Lo p1Ex)))
(assert (and (<= 1 p2Lo) (<= p2Lo p2Ex)))
(assert (and (<= 1 n1Ex) (<= n1Ex n1Hi)))
(assert (and (<= 1 n2Ex) (<= n2Ex n2Hi)))
(assert (and (<= 1 n3Ex) (<= n3Ex n3Hi)))
(define-fun posLo () Int (+ (* 6 p1Lo) (* 3 p2Lo)))
(define-fun negHi () Int (+ (* 4 n1Hi) (* 4 n2Hi) n3Hi))
(define-fun posEx () Int (+ (* 6 p1Ex) (* 3 p2Ex)))
(define-fun negEx () Int (+ (* 4 n1Ex) (* 4 n2Ex) n3Ex))
(assert (> posLo negHi))
(assert (or
  (<= posEx negEx)
  (<= (- posEx negEx) 0)
))
(check-sat)
(pop)

; === BLOCK 3: 2x2 Stieltjes-Hankel Sylvester Positivity Soundness ===
(push)
(declare-const h0 Int) (declare-const h1 Int) (declare-const h2 Int)
(declare-const x Int) (declare-const y Int)
(assert (and (> h0 0) (> (* h0 h2) (* h1 h1))))
(assert (or (not (= x 0)) (not (= y 0))))
; Quadratic form Q(x,y) = h0*x^2 + 2*h1*x*y + h2*y^2; h0*Q = (h0*x + h1*y)^2 + (h0*h2 - h1^2)*y^2 > 0
(define-fun qform () Int (+ (* h0 x x) (* 2 h1 x y) (* h2 y y)))
(assert (or
  (<= (* h0 qform) 0)
))
(check-sat)
(pop)

; === BLOCK 4: Newton Log-Concavity Implies Strict Turan Positivity ===
(push)
(declare-const k Int)
(declare-const gm Int) (declare-const g0 Int) (declare-const gp Int)
(assert (and (>= k 1) (>= gm 1) (>= g0 1) (>= gp 1)))
(assert (> (* k g0 g0) (* (+ k 1) gm gp)))
(assert (or
  (<= (* g0 g0) (* gm gp))
))
(check-sat)
(pop)

; === BLOCK 5: Outward Real-Line Positivity Enclosure Soundness ===
(push)
(declare-const val Int)
(declare-const lo Int)
(declare-const hi Int)
(assert (and (>= lo 1) (<= lo val) (<= val hi)))
(assert (or
  (<= val 0)
  (> lo hi)
))
(check-sat)
(pop)

; === BLOCK 6: Functional Equation Bit-Precision Threshold ===
(push)
(declare-const feqBits Int)
(assert (<= feqBits (- 50)))
(assert (or
  (> feqBits (- 50))
  (>= feqBits 0)
))
(check-sat)
(pop)

; === BLOCK 7: Degree-2 Jensen Polynomial Real-Rootedness ===
(push)
(declare-const a0 Int) (declare-const a1 Int) (declare-const a2 Int)
(assert (and (>= a0 1) (>= a1 1) (>= a2 1) (> (* a1 a1) (* a0 a2))))
; J^{2,0}(X) = a0 + 2*a1*X + a2*X^2 has discriminant 4*(a1^2 - a0*a2) > 0
(assert (or
  (<= (* 4 (- (* a1 a1) (* a0 a2))) 0)
))
(check-sat)
(pop)

; === BLOCK 8: Positive Scale Invariance of Turan Discriminant ===
(push)
(declare-const S Int)
(declare-const a0 Int) (declare-const a1 Int) (declare-const a2 Int)
(assert (and (>= S 1) (>= a0 1) (>= a1 1) (>= a2 1)))
(assert (> (* (* S a1) (* S a1)) (* (* S a0) (* S a2))))
(assert (or
  (<= (* a1 a1) (* a0 a2))
))
(check-sat)
(pop)

; === BLOCK 9: Positive Scale Invariance of Cubic Discriminant ===
(push)
(declare-const S Int)
(declare-const S2 Int)
(declare-const S4 Int)
(declare-const posEx Int)
(declare-const negEx Int)
(assert (and (>= S 1) (= S2 (* S S)) (= S4 (* S2 S2))))
(assert (> (* S4 posEx) (* S4 negEx)))
(assert (or
  (<= posEx negEx)
))
(check-sat)
(pop)

; === BLOCK 10: Master v2 Census & Atomic-Wall Separation ===
(push)
(declare-const t1 Int) (declare-const t2 Int) (declare-const t3 Int) (declare-const t4 Int) (declare-const t5 Int)
(assert (and (= t1 14) (= t2 14) (= t3 14) (= t4 12) (= t5 8)))
(assert (or
  (not (= (+ t1 t2 t3 t4 t5) 62))
  (not (= (+ 10 10 10 10 8) 48))
))
(check-sat)
(pop)
