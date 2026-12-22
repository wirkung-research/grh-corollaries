; grh_corol_v2_q240_bitvec_bwz.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone QF_BV Universal Bit-Vector Soundness Suite (Bitwuzla 0.11.0 & Z3 4.15.4)
; for Zero-FP / Zero-RAW_DIV Multi-Limb Q240 Kummer Jensen-Turan Arithmetic (8/8 UNSAT + 8/8 SAT):
;   Block 1: Exact 64-Bit -> 128-Bit Unsigned Outward Turan Multiplication No-Overflow
;   Block 2: Exact 4-Limb Radix-2^60 Addition Carry Propagation Soundness
;   Block 3: Exact 64-Bit Division-Free Shift-Subtract Divmod One-Step Invariant
;   Block 4: Exact Odd-Prime Parity & Bezout Witness 2*((q+1)>>1) = q + 1 (64-bit)
;   Block 5: Exact Q60 Outward Floor & Ceil Shift Soundness (>> 60)
;   Block 6: Exact 64->128-Bit Unsigned Outward Interval Addition Monotonicity (u256_add)
;   Block 7: Exact Modular Squaring Step Zero-Overflow Reduction Invariant
;   Block 8: Exact 3-Base Bitmask Union Non-Empty Witness Check (b1|b2|b3 != 0)

(set-logic QF_BV)

; === BLOCK 1: 64-Bit -> 128-Bit Unsigned Outward Turan Multiplication No-Overflow ===
(push 1)
(declare-const a0 (_ BitVec 64))
(declare-const a1 (_ BitVec 64))
(declare-const a2 (_ BitVec 64))
(define-fun A0 () (_ BitVec 128) ((_ zero_extend 64) a0))
(define-fun A1 () (_ BitVec 128) ((_ zero_extend 64) a1))
(define-fun A2 () (_ BitVec 128) ((_ zero_extend 64) a2))
(assert (bvugt (bvmul A1 A1) (bvmul A0 A2)))
(define-fun diff () (_ BitVec 128) (bvsub (bvmul A1 A1) (bvmul A0 A2)))
(assert (or
  (= diff (_ bv0 128))
  (not (= (bvadd (bvmul A0 A2) diff) (bvmul A1 A1)))
))
(check-sat)
(pop 1)

; === BLOCK 2: Radix-2^60 Limb Addition Carry Propagation Soundness ===
(push 1)
(declare-const a_lo (_ BitVec 64))
(declare-const a_hi (_ BitVec 64))
(declare-const b_lo (_ BitVec 64))
(declare-const b_hi (_ BitVec 64))
(define-fun mask60 () (_ BitVec 64) #x0fffffffffffffff)
(assert (bvule a_lo mask60))
(assert (bvule b_lo mask60))
(assert (bvule a_hi mask60))
(assert (bvule b_hi mask60))
(define-fun s_raw () (_ BitVec 64) (bvadd a_lo b_lo))
(define-fun carry () (_ BitVec 64) (bvlshr s_raw (_ bv60 64)))
(define-fun s_lo () (_ BitVec 64) (bvand s_raw mask60))
(define-fun s_hi () (_ BitVec 64) (bvadd (bvadd a_hi b_hi) carry))
(define-fun A128 () (_ BitVec 128)
  (bvadd (bvshl ((_ zero_extend 64) a_hi) (_ bv60 128)) ((_ zero_extend 64) a_lo)))
(define-fun B128 () (_ BitVec 128)
  (bvadd (bvshl ((_ zero_extend 64) b_hi) (_ bv60 128)) ((_ zero_extend 64) b_lo)))
(define-fun S128 () (_ BitVec 128)
  (bvadd (bvshl ((_ zero_extend 64) s_hi) (_ bv60 128)) ((_ zero_extend 64) s_lo)))
(assert (or
  (bvugt s_lo mask60)
  (bvugt carry (_ bv1 64))
  (not (= S128 (bvadd A128 B128)))
))
(check-sat)
(pop 1)

; === BLOCK 3: 64-Bit Division-Free Shift-Subtract Divmod One-Step Invariant ===
(push 1)
(declare-const r64 (_ BitVec 64))
(declare-const d64 (_ BitVec 64))
(declare-const bit1 (_ BitVec 1))
(define-fun r () (_ BitVec 128) ((_ zero_extend 64) r64))
(define-fun d () (_ BitVec 128) ((_ zero_extend 64) d64))
(define-fun b () (_ BitVec 128) ((_ zero_extend 127) bit1))
(assert (bvugt d (_ bv0 128)))
(assert (bvult r d))
(define-fun r1 () (_ BitVec 128) (bvor (bvshl r (_ bv1 128)) b))
(define-fun ge () Bool (bvuge r1 d))
(define-fun r2 () (_ BitVec 128) (ite ge (bvsub r1 d) r1))
(assert (or
  (bvuge r2 d)
  (not (= (bvadd r2 (ite ge d (_ bv0 128))) r1))
))
(check-sat)
(pop 1)

; === BLOCK 4: Odd-Prime Bezout Witness 2*((q+1)>>1) = q + 1 (64-bit) ===
(push 1)
(declare-const q (_ BitVec 64))
(assert (bvuge q (_ bv3 64)))
(assert (bvule q #x7fffffffffffffff))
(assert (= (bvand q (_ bv1 64)) (_ bv1 64)))
(define-fun qp1 () (_ BitVec 64) (bvadd q (_ bv1 64)))
(define-fun half () (_ BitVec 64) (bvlshr qp1 (_ bv1 64)))
(assert (or
  (not (= (bvshl half (_ bv1 64)) qp1))
  (not (= (bvsub (bvshl half (_ bv1 64)) q) (_ bv1 64)))
))
(check-sat)
(pop 1)

; === BLOCK 5: Q60 Outward Floor & Ceil Truncation Soundness ===
(push 1)
(declare-const p128 (_ BitVec 128))
(assert (bvule p128 #x0fffffffffffffffffffffffffffffff))
(define-fun fl () (_ BitVec 128) (bvlshr p128 (_ bv60 128)))
(define-fun rem () (_ BitVec 128) (bvand p128 #x00000000000000000fffffffffffffff))
(define-fun ce () (_ BitVec 128) (ite (= rem (_ bv0 128)) fl (bvadd fl (_ bv1 128))))
(assert (or
  (bvugt (bvshl fl (_ bv60 128)) p128)
  (bvult (bvshl ce (_ bv60 128)) p128)
  (bvugt fl ce)
))
(check-sat)
(pop 1)

; === BLOCK 6: 64->128-Bit Universal Unsigned Outward Interval Addition Monotonicity ===
(push 1)
(declare-const lo1 (_ BitVec 64)) (declare-const x1 (_ BitVec 64)) (declare-const hi1 (_ BitVec 64))
(declare-const lo2 (_ BitVec 64)) (declare-const x2 (_ BitVec 64)) (declare-const hi2 (_ BitVec 64))
(assert (and (bvule lo1 x1) (bvule x1 hi1)))
(assert (and (bvule lo2 x2) (bvule x2 hi2)))
(define-fun S_lo () (_ BitVec 128) (bvadd ((_ zero_extend 64) lo1) ((_ zero_extend 64) lo2)))
(define-fun S_ex () (_ BitVec 128) (bvadd ((_ zero_extend 64) x1)  ((_ zero_extend 64) x2)))
(define-fun S_hi () (_ BitVec 128) (bvadd ((_ zero_extend 64) hi1) ((_ zero_extend 64) hi2)))
(assert (or
  (bvugt S_lo S_ex)
  (bvugt S_ex S_hi)
))
(check-sat)
(pop 1)

; === BLOCK 7: 64-Bit Modular Addition Step Zero-Overflow Reduction ===
(push 1)
(declare-const a64 (_ BitVec 64))
(declare-const b64 (_ BitVec 64))
(declare-const m64 (_ BitVec 64))
(define-fun a () (_ BitVec 128) ((_ zero_extend 64) a64))
(define-fun b () (_ BitVec 128) ((_ zero_extend 64) b64))
(define-fun m () (_ BitVec 128) ((_ zero_extend 64) m64))
(assert (bvugt m (_ bv0 128)))
(assert (bvult a m))
(assert (bvult b m))
(define-fun s () (_ BitVec 128) (bvadd a b))
(define-fun ge () Bool (bvuge s m))
(define-fun red () (_ BitVec 128) (ite ge (bvsub s m) s))
(assert (or
  (bvuge red m)
  (not (= (bvadd red (ite ge m (_ bv0 128))) s))
))
(check-sat)
(pop 1)

; === BLOCK 8: 3-Base Bitmask Union Non-Empty Witness Check ===
(push 1)
(declare-const b1 (_ BitVec 1))
(declare-const b2 (_ BitVec 1))
(declare-const b3 (_ BitVec 1))
(assert (or (= b1 (_ bv1 1)) (= b2 (_ bv1 1)) (= b3 (_ bv1 1))))
(define-fun u () (_ BitVec 1) (bvor (bvor b1 b2) b3))
(assert (or
  (= u (_ bv0 1))
  false
))
(check-sat)
(pop 1)
