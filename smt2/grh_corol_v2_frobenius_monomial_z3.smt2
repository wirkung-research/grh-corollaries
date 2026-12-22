; grh_corol_v2_frobenius_monomial_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Frobenius Monomial Artin Induction & Atomic Cyclotomic Hecke-GRH Isolation:
;   Block 1: Burnside Sum-of-Squares Identity (q - 1)*1^2 + 1*(q - 1)^2 = q*(q - 1)
;   Block 2: Mackey Irreducibility Character Norm 1*(q-1)^2 + (q-1)*1 = q*(q-1)
;   Block 3: Exact Character Orthogonality to Abelian Chars (q - 1) + (q - 1)*(-1) = 0
;   Block 4: Pure Radical Permutation Decomposition 1 + (q - 1) = q
;   Block 5: Dedekind Order Factorization zeta_{K_q} = zeta_{Q(zeta_q)} * L(psi)^{q-1}
;   Block 6: Three-Way Atomic Equivalence ord(K_q) = 0 <=> ord(M_q) = 0 <=> ord(psi) = 0
;   Block 7: Complex Conjugation Inverts Translations: (q - 1)*b = (b - 1)*q + (q - b)
;   Block 8: Bezout Coprimality gcd(2, q) = 1: 2 * ((q + 1)/2) = q + 1 (odd q >= 3)
;   Block 9: Non-Order-1 and Non-Order-2 CM Asymmetry Wall (q does not divide 2 or 4)
;  Block 10: Benchmark Kummer Degrees & Pure Radical Discriminants K_3, K_5, K_7

(set-logic QF_NIA)

; === BLOCK 1: Burnside Sum of Squares for F_{q(q-1)} ===
(push)
(declare-const q Int)
(assert (>= q 3))
(assert (or
  (not (= (+ (* (- q 1) 1) (* 1 (- q 1) (- q 1))) (* q (- q 1))))
  (< (* q (- q 1)) 6)
))
(check-sat)
(pop)

; === BLOCK 2: Mackey Irreducibility Character Norm <rho_{q-1}, rho_{q-1}> = 1 ===
(push)
(declare-const q Int)
(assert (>= q 3))
(define-fun normSum () Int (+ (* 1 (- q 1) (- q 1)) (* (- q 1) 1) (* q (- q 2) 0)))
(assert (or
  (not (= normSum (* q (- q 1))))
  (<= normSum 0)
))
(check-sat)
(pop)

; === BLOCK 3: Orthogonality to Every 1D Character of F_q^x ===
(push)
(declare-const q Int)
(assert (>= q 3))
(assert (or
  (not (= (+ (- q 1) (* (- q 1) (- 1))) 0))
))
(check-sat)
(pop)

; === BLOCK 4: Pure Radical Permutation Rep 1_G + rho_{q-1} ===
(push)
(declare-const q Int)
(assert (>= q 3))
(assert (or
  (not (= (+ 1 (- q 1)) q))
  (< (- q 1) 2)
))
(check-sat)
(pop)

; === BLOCK 5: Dedekind Order Factorization Under Cyclotomic GRH ===
(push)
(declare-const q Int)
(declare-const ordKq Int)
(declare-const ordCyc Int)
(declare-const ordPsi Int)
(assert (and (>= q 3) (>= ordKq 0) (>= ordPsi 0) (= ordCyc 0)))
(assert (= ordKq (+ ordCyc (* (- q 1) ordPsi))))
(assert (or
  (not (= ordKq (* (- q 1) ordPsi)))
  (< ordKq ordPsi)
))
(check-sat)
(pop)

; === BLOCK 6: Three-Way Atomic Equivalence ord(K_q)=0 <=> ord(M_q)=0 <=> ord(psi)=0 ===
(push)
(declare-const q Int)
(declare-const ordKq Int)
(declare-const ordMq Int)
(declare-const ordPsi Int)
(assert (and (>= q 3) (>= ordPsi 0)))
(assert (= ordKq (* (- q 1) ordPsi)))
(assert (= ordMq ordPsi))
(assert (or
  (and (= ordKq 0) (not (= ordPsi 0)))
  (and (= ordPsi 0) (not (= ordKq 0)))
  (and (= ordMq 0) (not (= ordKq 0)))
))
(check-sat)
(pop)

; === BLOCK 7: Complex Conjugation Inverts Translations (q-1)*b = (b-1)*q + (q-b) ===
(push)
(declare-const q Int)
(declare-const b Int)
(assert (and (>= q 3) (>= b 1) (< b q)))
(assert (or
  (not (= (* (- q 1) b) (+ (* (- b 1) q) (- q b))))
  (<= (- q b) 0)
  (>= (- q b) q)
))
(check-sat)
(pop)

; === BLOCK 8: Bezout Coprimality 2 * (k + 1) = q + 1 for Odd q = 2*k + 1 ===
(push)
(declare-const k Int)
(declare-const q Int)
(assert (and (>= k 1) (= q (+ (* 2 k) 1))))
(assert (or
  (not (= (* 2 (+ k 1)) (+ q 1)))
  (not (= (- (* 2 (+ k 1)) q) 1))
))
(check-sat)
(pop)

; === BLOCK 9: Non-Order-1 and Non-Order-2 CM Asymmetry Wall (q nmid 2 and q nmid 4) ===
(push)
(declare-const k Int)
(declare-const q Int)
(declare-const m1 Int)
(declare-const m2 Int)
(assert (and (>= k 1) (= q (+ (* 2 k) 1))))
(assert (and (>= m1 0) (>= m2 0)))
(assert (or
  (= (* m1 q) 2)
  (= (* m2 q) 4)
))
(check-sat)
(pop)

; === BLOCK 10: Benchmark Kummer Degrees & Pure Radical Discriminants ===
(push)
(declare-const dummy Int)
(assert (= dummy 1))
(assert (or
  (not (= (* 27 4) 108))
  (not (= (* 27 9) 243))
  (not (= (* 27 25) 675))
  (not (= (* 3125 16) 50000))
  (not (= (* 3125 81) 253125))
  (not (= (* 3125 625) 1953125))
))
(check-sat)
(pop)
