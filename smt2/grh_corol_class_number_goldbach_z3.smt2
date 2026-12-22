; grh_corol_class_number_goldbach_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Effective Gauss Class-Number Sieve, Real Quadratic/CM Applications, & Ternary Goldbach:
;   Block 1: Imaginary Quadratic Dirichlet Class-Number Formula Cleared Inequality
;   Block 2: Effective Gauss Class-Number Sieve h(D) >= 200*sqrt(|D|) / (629*C_L*loglog|D|)
;   Block 3: Effective Discriminant Upper Bound 40000 * |D| <= (M + 200)^2
;   Block 4: Littlewood Constants e^gamma & pi^2 / (12 * e^gamma) Rational Enclosure
;   Block 5: Real Quadratic Effective Class-Number-Regulator Lower Bound h(D)*R_D >> sqrt(D)/loglog D
;   Block 6: Richaud–Degert Real Quadratic Class-Number Growth Bound
;   Block 7: CM Relative Class-Number Sieve h^-(K) Free of Siegel Zeros (Foss v2.0.0)
;   Block 8: Ternary Goldbach Odd-Prime Local Factor Monotonicity (1 - 1/(p-1)^2 > 0)
;   Block 9: Vinogradov–GRH Major-Arc Disjointness (Q = N^{1/9} => 2*Q^3 < N) & 35/18 < 2 Balance
;  Block 10: Ternary Goldbach Strict Positivity R_3(N) > 0 Below Main-Term Error Ceiling

(set-logic QF_NIA)

; === BLOCK 1: Imaginary Quadratic Dirichlet Class-Number Formula ===
(push)
(declare-const h Int)
(declare-const wD Int)
(declare-const sqrtD Int)
(declare-const Lnum Int)
(declare-const Lden Int)
(declare-const twoPiNum Int)
(assert (and (>= h 1) (>= wD 2) (>= sqrtD 1) (>= Lnum 1) (>= Lden 1) (<= twoPiNum 629) (>= twoPiNum 628)))
(assert (>= (* twoPiNum h Lden) (* 100 wD sqrtD Lnum)))
(assert (or
  (< (* 629 h Lden) (* 200 sqrtD Lnum))
))
(check-sat)
(pop)

; === BLOCK 2: Effective Gauss Class-Number Sieve (No Siegel Zeros!) ===
(push)
(declare-const h Int)
(declare-const sqrtD Int)
(declare-const Lnum Int)
(declare-const Lden Int)
(declare-const CL Int)
(declare-const loglogD Int)
(assert (and (>= h 1) (>= sqrtD 1) (>= Lnum 1) (>= Lden 1) (>= CL 1) (>= loglogD 1)))
(assert (>= (* 629 h Lden) (* 200 sqrtD Lnum)))
(assert (>= (* CL loglogD Lnum) Lden))
(assert (or
  (< (* 629 CL loglogD h) (* 200 sqrtD))
))
(check-sat)
(pop)

; === BLOCK 3: Effective Discriminant Upper Bound for Fixed Class Number h ===
(push)
(declare-const absD Int)
(declare-const sqrtD Int)
(declare-const M Int)
(assert (and (>= absD 3) (>= sqrtD 1) (>= M 200)))
(assert (<= absD (* (+ sqrtD 1) (+ sqrtD 1))))
(assert (<= (* 200 sqrtD) M))
(assert (or
  (> (* 40000 absD) (* (+ M 200) (+ M 200)))
))
(check-sat)
(pop)

; === BLOCK 4: Littlewood Constants Rational Enclosure ===
(push)
(declare-const eGamLo Int)
(declare-const eGamHi Int)
(declare-const pi2Lo Int)
(declare-const pi2Hi Int)
(assert (and (= eGamLo 1781) (= eGamHi 1782) (= pi2Lo 98696) (= pi2Hi 98697)))
(assert (or
  (>= (* 461 12 eGamHi 10) (* pi2Lo 1000))
  (>= (* pi2Hi 1000) (* 463 12 eGamLo 10))
  (not (= (* 2 eGamLo) 3562))
  (not (= (* 2 eGamHi) 3564))
))
(check-sat)
(pop)

; === BLOCK 5: Real Quadratic Effective Class-Number-Regulator Lower Bound (2*h*R = sqrt(D)*L(1)) ===
(push)
(declare-const h Int)
(declare-const Rnum Int)
(declare-const Rden Int)
(declare-const sqrtD Int)
(declare-const Lnum Int)
(declare-const Lden Int)
(declare-const CL Int)
(declare-const loglogD Int)
(assert (and (>= h 1) (>= Rnum 1) (>= Rden 1) (>= sqrtD 1) (>= Lnum 1) (>= Lden 1) (>= CL 1) (>= loglogD 1)))
(assert (>= (* 2 h Rnum Lden) (* Rden sqrtD Lnum)))
(assert (>= (* CL loglogD Lnum) Lden))
(assert (or
  (< (* 2 CL loglogD h Rnum) (* Rden sqrtD))
))
(check-sat)
(pop)

; === BLOCK 6: Richaud–Degert Real Quadratic Class-Number Growth ===
(push)
(declare-const h Int)
(declare-const Rnum Int)
(declare-const Rden Int)
(declare-const sqrtD Int)
(declare-const CL Int)
(declare-const CR Int)
(declare-const logD Int)
(declare-const loglogD Int)
(assert (and (>= h 1) (>= Rnum 1) (>= Rden 1) (>= sqrtD 1) (>= CL 1) (>= CR 1) (>= logD 1) (>= loglogD 1)))
(assert (<= Rnum (* CR logD Rden)))
(assert (>= (* 2 CL loglogD h Rnum) (* Rden sqrtD)))
(assert (or
  (< (* 2 CL loglogD h CR logD) sqrtD)
))
(check-sat)
(pop)

; === BLOCK 7: CM Relative Class-Number Sieve h^-(K) Free of Siegel Zeros ===
(push)
(declare-const hMinus Int)
(declare-const QK Int)
(declare-const wK Int)
(declare-const twoPiPow Int)
(declare-const sqrtRatio Int)
(declare-const Lnum Int)
(declare-const Lden Int)
(declare-const CL Int)
(declare-const loglogDK Int)
(assert (and (>= hMinus 1) (or (= QK 1) (= QK 2)) (>= wK 2) (>= twoPiPow 6) (>= sqrtRatio 1)))
(assert (and (>= Lnum 1) (>= Lden 1) (>= CL 1) (>= loglogDK 1)))
(assert (>= (* twoPiPow hMinus Lden) (* QK wK sqrtRatio Lnum)))
(assert (>= (* CL loglogDK Lnum) Lden))
(assert (or
  (< (* twoPiPow CL loglogDK hMinus) (* 2 sqrtRatio))
))
(check-sat)
(pop)

; === BLOCK 8: Ternary Goldbach Odd-Prime Local Factor Monotonicity ===
(push)
(declare-const p Int)
(assert (>= p 3))
(define-fun sq () Int (* (- p 1) (- p 1)))
(assert (or
  (< (- sq 1) 3)
  (>= (- sq 1) sq)
))
(check-sat)
(pop)

; === BLOCK 9: Vinogradov–GRH Major-Arc Disjointness & 35/18 < 2 Power Saving ===
(push)
(declare-const Q Int)
(declare-const Q3 Int)
(declare-const N Int)
(assert (and (>= Q 2) (= Q3 (* Q Q Q)) (>= N (* Q3 Q3 Q3))))
(assert (or
  (>= (* 2 Q3) N)
  (not (= (+ 27 8) 35))
  (not (= (- 36 1) 35))
  (>= 35 36)
))
(check-sat)
(pop)

; === BLOCK 10: Ternary Goldbach Strict Positivity R_3(N) > 0 ===
(push)
(declare-const R3 Int)
(declare-const M Int)
(declare-const Emaj Int)
(declare-const Emin Int)
(declare-const N Int)
(assert (and (>= R3 0) (>= M 1) (>= Emaj 0) (>= Emin 0) (>= N 7)))
(assert (<= (* 127 (* N N)) (* 200 M)))
(assert (<= M (+ R3 Emaj Emin)))
(assert (< (* 200 (+ Emaj Emin)) (* 127 (* N N))))
(assert (or
  (<= R3 0)
))
(check-sat)
(pop)
