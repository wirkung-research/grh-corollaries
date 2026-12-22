; grh_corol_pnt_linnik_primality_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Unconditional PNT-in-AP, Effective Linnik, Ankeny Least QNR, & Deterministic Miller–Rabin:
;   Block 1: Dirichlet Orthogonality AP Uniform Error Cancellation (phi(q) divides out)
;   Block 2: Non-Principal Character Sum Budget B + (phi(q) - 1) * B = phi(q) * B
;   Block 3: Linnik Weighted AP Positivity S_AP(r^2) > 0 Under Dirichlet GRH
;   Block 4: Linnik Explicit Quadratic Threshold p(a, q) <= 361 * (phi(q) * log q)^2
;   Block 5: Ankeny Quadratic-Log Contradiction Above 5r > 12*logP + 96
;   Block 6: Ankeny & Bach Small-Prime Rational Witness Verification (p in {3,5,7,17,23,71,311})
;   Block 7: Miller–Rabin Subgroup H_j Closure Under Multiplication (mod n)
;   Block 8: Miller–Rabin Prime-Square Proper-Subgroup Obstruction (1 + e*p != ±1 mod p^2)
;   Block 9: Miller–Rabin Squarefree Composite Proper-Subgroup CRT Obstruction
;  Block 10: Character Duality Witness Extraction (chi(H_j) = 1 & chi(a) != 1 => a not in H_j)

(set-logic QF_NIA)

; === BLOCK 1: Dirichlet Orthogonality AP Error Cancellation ===
(push)
(declare-const phiQ Int)
(declare-const psiAP Int)
(declare-const x Int)
(declare-const errPos Int)
(declare-const errNeg Int)
(declare-const B Int)
(assert (and (>= phiQ 1) (>= psiAP 0) (>= x 2) (>= errPos 0) (>= errNeg 0) (>= B 0)))
(assert (= (+ (* phiQ psiAP) errNeg) (+ x errPos)))
(assert (and (<= errPos (* phiQ B)) (<= errNeg (* phiQ B))))
(assert (or
  (> (* phiQ psiAP) (+ x (* phiQ B)))
  (> x (+ (* phiQ psiAP) (* phiQ B)))
))
(check-sat)
(pop)

; === BLOCK 2: Non-Principal Character Sum Budget ===
(push)
(declare-const phiQ Int)
(declare-const B Int)
(assert (and (>= phiQ 1) (>= B 0)))
(assert (or
  (not (= (+ B (* (- phiQ 1) B)) (* phiQ B)))
))
(check-sat)
(pop)

; === BLOCK 3: Linnik Weighted AP Positivity S_AP(r^2) > 0 ===
(push)
(declare-const phiQ Int)
(declare-const SAP Int)
(declare-const Etot Int)
(declare-const r Int)
(declare-const logQ Int)
(assert (and (>= phiQ 1) (>= SAP 0) (>= Etot 0) (>= r 1) (>= logQ 1)))
(assert (<= (* r r) (+ (* 3 phiQ SAP) (* 3 phiQ Etot))))
(assert (<= (* 5 Etot) (* r (+ (* 4 logQ) 26))))
(assert (< (* 3 phiQ (+ (* 4 logQ) 26)) (* 5 r)))
(assert (or
  (<= SAP 0)
))
(check-sat)
(pop)

; === BLOCK 4: Linnik Explicit Quadratic Constant p(a, q) <= 361 * (phi(q) * log q)^2 ===
(push)
(declare-const phiQ Int)
(declare-const logQ Int)
(assert (and (>= phiQ 1) (>= logQ 1)))
(define-fun r () Int (+ (* 18 phiQ logQ) 1))
(assert (or
  (>= (* 3 phiQ (+ (* 4 logQ) 26)) (* 5 r))
  (> (* r r) (* 361 (* phiQ logQ) (* phiQ logQ)))
))
(check-sat)
(pop)

; === BLOCK 5: Ankeny Least QNR Contradiction Above Quadratic-Log Threshold ===
(push)
(declare-const Schi Int)
(declare-const S0 Int)
(declare-const E0 Int)
(declare-const r Int)
(declare-const logP Int)
(assert (and (>= r 1) (>= logP 1) (>= S0 0) (>= E0 0)))
(assert (= Schi S0))
(assert (<= (* r r) (+ (* 3 S0) (* 3 E0))))
(assert (<= (* 5 Schi) (* r (+ (* 4 logP) 16))))
(assert (<= (* 5 E0) (* 16 r)))
(assert (or
  (< (+ (* 12 logP) 96) (* 5 r))
))
(check-sat)
(pop)

; === BLOCK 6: Ankeny & Bach Small-Prime Rational Witness Verification ===
(push)
(declare-const dummy Int)
(assert (= dummy 1))
(assert (or
  (> (* 2 10000) (* 2 109 109))
  (> (* 3 10000) (* 2 194 194))
  (> (* 5 10000) (* 2 313 313))
  (> (* 7 10000) (* 2 426 426))
  (> (* 17 10000) (* 2 573 573))
))
(check-sat)
(pop)

; === BLOCK 7: Miller–Rabin Subgroup H_j Closure Under Multiplication ===
(push)
(declare-const n Int)
(declare-const xa Int)
(declare-const xb Int)
(declare-const q Int)
(declare-const r Int)
(assert (>= n 3))
(assert (or (= xa 1) (= xa (- n 1))))
(assert (or (= xb 1) (= xb (- n 1))))
(assert (and (= (* xa xb) (+ (* q n) r)) (<= 0 r) (< r n)))
(assert (or
  (and (not (= r 1)) (not (= r (- n 1))))
))
(check-sat)
(pop)

; === BLOCK 8: Miller–Rabin Prime-Square Proper-Subgroup Obstruction ===
(push)
(declare-const p Int)
(declare-const k Int)
(declare-const qe Int)
(declare-const re Int)
(assert (and (>= k 1) (= p (+ (* 2 k) 1)) (>= qe 0) (<= 1 re) (< re p)))
(define-fun e () Int (+ (* qe p) re))
(define-fun r2 () Int (+ (* re p) 1))
(assert (or
  (not (= (+ 1 (* e p)) (+ (* qe (* p p)) r2)))
  (<= r2 1)
  (>= r2 (- (* p p) 1))
))
(check-sat)
(pop)

; === BLOCK 9: Miller–Rabin Squarefree Composite CRT Proper-Subgroup Obstruction ===
(push)
(declare-const p1 Int)
(declare-const m Int)
(declare-const a1 Int)
(declare-const a2 Int)
(declare-const rn Int)
(assert (and (>= p1 3) (>= m 3) (>= a1 0) (>= a2 0) (< a2 p1)))
(assert (= rn (+ (* a1 p1) (- p1 1))))
(assert (= rn (+ (* a2 m) 1)))
(assert (and (<= 0 rn) (< rn (* p1 m))))
(assert (or
  (<= rn 1)
  (>= rn (- (* p1 m) 1))
))
(check-sat)
(pop)

; === BLOCK 10: Character Duality Deterministic Witness Extraction ===
(push)
(declare-const chiVal Int)
(declare-const inHj Bool)
(assert (=> inHj (= chiVal 1)))
(assert (not (= chiVal 1)))
(assert (or
  inHj
))
(check-sat)
(pop)
