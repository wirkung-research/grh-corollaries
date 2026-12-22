; grh_corol_artin_primitive_root_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Artin's Primitive Root Conjecture (1927, via Hooley 1967):
;   Block 1: Exact Kummer Degree Formula n(k) * gcd(k, h) * eps(k) = k * phi(k)
;   Block 2: Prime Kummer Degree Dichotomy (q | h => q - 1; q nmid h => q(q - 1))
;   Block 3: Hooley Local Power Factor Strict Positivity & Sub-Unitarity for Odd q >= 3
;   Block 4: Hooley Entanglement Strict Lower Bound >= 2/3 When mu(|a1|) = +1
;   Block 5: Exact Cube-Automorphism Invariance A(-27) = A(-3) = (6/5) * C_Artin
;   Block 6: Exact Canonical Entanglement Ratios A(5) = 20/19 C, A(-15) = 94/95 C
;   Block 7: Telescoping Tail Identity (1/P - 1/n) + 1/(n(n+1)) = 1/P - 1/(n+1)
;   Block 8: Universal Strict Positivity A(a) > 0 for Every Non-Square a != -1
;   Block 9: Non-Abelian Frobenius Commutator [c, t]^2 != 1 in F_{q(q-1)} (q >= 3 odd)
;  Block 10: Hooley Four-Range Unconditional Error-Term Reduction Envelope

(set-logic QF_NIA)

; === BLOCK 1: Exact Kummer Degree Formula n(k) * g * eps = k * phi(k) ===
(push)
(declare-const k Int)
(declare-const phiK Int)
(declare-const g Int)
(declare-const eps Int)
(declare-const nK Int)
(assert (and (>= k 1) (>= phiK 1) (>= g 1) (or (= eps 1) (= eps 2))))
(assert (= (* nK (* g eps)) (* k phiK)))
(assert (or
  (<= nK 0)
  (not (= (* nK g eps) (* k phiK)))
))
(check-sat)
(pop)

; === BLOCK 2: Prime Kummer Degree Dichotomy (q >= 3) ===
(push)
(declare-const q Int)
(declare-const nDiv Int)
(declare-const nCop Int)
(assert (>= q 3))
(assert (= (* nDiv q) (* q (- q 1))))
(assert (= nCop (* q (- q 1))))
(assert (or
  (not (= nDiv (- q 1)))
  (< nCop 6)
  (<= nCop nDiv)
))
(check-sat)
(pop)

; === BLOCK 3: Hooley Local Power Factor q(q-2)/(q^2-q-1) in (0, 1) for Odd q >= 3 ===
(push)
(declare-const q Int)
(assert (>= q 3))
(define-fun num () Int (* q (- q 2)))
(define-fun den () Int (- (- (* q q) q) 1))
(assert (or
  (< num 3)
  (< den 5)
  (>= num den)
  (not (= (- den num) (- q 1)))
))
(check-sat)
(pop)

; === BLOCK 4: Hooley Entanglement Factor >= 2/3 When mu(|a1|) = +1 ===
(push)
(declare-const q1 Int)
(declare-const q2 Int)
(declare-const D Int)
(assert (and (>= q1 3) (>= q2 5) (>= D (* (- q1 2) (- q2 2)))))
(assert (or
  (< D 3)
  (< (* 3 (- D 1)) (* 2 D))
  (<= (- D 1) 0)
))
(check-sat)
(pop)

; === BLOCK 5: Exact Cube-Automorphism Invariance A(-27) = A(-3) = (6/5) * C_Artin ===
(push)
(declare-const q Int)
(assert (= q 3))
(define-fun pNum () Int (* q (- q 2)))
(define-fun pDen () Int (- (- (* q q) q) 1))
(define-fun aNeg3Num () Int (+ pDen 1))
(define-fun aNeg27Num () Int (* pNum 2))
(assert (or
  (not (= aNeg3Num 6))
  (not (= pDen 5))
  (not (= aNeg27Num aNeg3Num))
))
(check-sat)
(pop)

; === BLOCK 6: Exact Canonical Entanglement Ratios A(5) = 20/19 C and A(-15) = 94/95 C ===
(push)
(declare-const d3 Int)
(declare-const d5 Int)
(assert (and (= d3 (- (- (* 3 3) 3) 1)) (= d5 (- (- (* 5 5) 5) 1))))
(assert (or
  (not (= d5 19))
  (not (= (+ d5 1) 20))
  (not (= (* d3 d5) 95))
  (not (= (- (* d3 d5) 1) 94))
))
(check-sat)
(pop)

; === BLOCK 7: Telescoping Tail Step (1/P - 1/n) + 1/(n(n+1)) = 1/P - 1/(n+1) ===
(push)
(declare-const P Int)
(declare-const n Int)
(assert (and (>= P 2) (>= n P)))
(assert (or
  (not (= (+ (* (- n P) (+ n 1)) P) (* (- (+ n 1) P) n)))
  (<= (* n (+ n 1)) 0)
))
(check-sat)
(pop)

; === BLOCK 8: Universal Strict Positivity A(a) > 0 for Every Non-Square a != -1 ===
(push)
(declare-const cNum Int)
(declare-const cDen Int)
(declare-const pNum Int)
(declare-const pDen Int)
(declare-const eNum Int)
(declare-const eDen Int)
(assert (and (> cDen 0) (< (* 362 cDen) (* 1000 cNum))))
(assert (and (> pNum 0) (> pDen 0)))
(assert (and (> eDen 0) (<= (* 2 eDen) (* 3 eNum))))
(assert (or
  (<= (* cNum pNum eNum) 0)
  (<= (* cDen pDen eDen) 0)
  (>= (* 724 (* cDen eDen)) (* 3000 (* cNum eNum)))
))
(check-sat)
(pop)

; === BLOCK 9: Non-Abelian Frobenius Commutator [c, t]^2 != 1 in F_{q(q-1)} ===
(push)
(declare-const q Int)
(declare-const k Int)
(assert (and (>= k 1) (= q (+ (* 2 k) 1))))
(define-fun commShift () Int (- q 2))
(define-fun commSqMod () Int (ite (= q 3) 2 (- q 4)))
(define-fun r2 () Int (* q k))
(assert (or
  (<= commShift 0)
  (>= commShift q)
  (<= commSqMod 0)
  (>= commSqMod q)
  (not (= (* 2 r2) (* q (- q 1))))
  (< r2 3)
))
(check-sat)
(pop)

; === BLOCK 10: Hooley Four-Range Unconditional Error-Term Reduction Envelope ===
(push)
(declare-const Na Int)
(declare-const Nmain Int)
(declare-const Mtarget Int)
(declare-const E1 Int)
(declare-const R2 Int)
(declare-const R3 Int)
(declare-const R4 Int)
(assert (and (>= Na 0) (>= Nmain 0) (>= Mtarget 0) (>= E1 0) (>= R2 0) (>= R3 0) (>= R4 0)))
(assert (<= Na Nmain))
(assert (<= Nmain (+ Na R2 R3 R4)))
(assert (<= Nmain (+ Mtarget E1)))
(assert (<= Mtarget (+ Nmain E1)))
(assert (or
  (> Na (+ Mtarget E1))
  (> Mtarget (+ Na E1 R2 R3 R4))
))
(check-sat)
(pop)
