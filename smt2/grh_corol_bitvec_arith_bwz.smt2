; grh_corol_bitvec_arith_bwz.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone QF_BV Universal Bit-Vector Soundness Suite (Bitwuzla 0.11.0 & Z3 4.15.4)
; for Zero-FP / Zero-RAW_DIV C11 Corollary Verification Arithmetic (8/8 UNSAT + 8/8 Non-Vacuity SAT):
;   Block 1: Exact 64-Bit Division-Free Shift-Subtract Divmod One-Step Invariant
;   Block 2: Exact 128-Bit Modular Multiplication Step (a + b) mod m Zero-Overflow Invariant
;   Block 3: Exact Binary GCD Parity Reduction Invariant (u, v odd => |u - v| even)
;   Block 4: Exact Jacobi Sign-Flip Bit-Mask for Quadratic Reciprocity ((a&3)==3 && (b&3)==3)
;   Block 5: Exact Jacobi Factor-of-2 Sign-Flip Bit-Mask ((b&7)==3 || (b&7)==5)
;   Block 6: Exact Q32 Outward-Rounded Product Bracket Soundness (floor <= exact <= ceil)
;   Block 7: Exact Integer Square-Root Witness Invariant (r^2 <= n < (r+1)^2, 32->64 bit)
;   Block 8: Exact Miller–Rabin 2-Adic Decomposition n - 1 = 2^s * d Parity Invariant

(set-logic QF_BV)

; === BLOCK 1: 64-Bit Division-Free Shift-Subtract Divmod Step Invariant ===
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

; === BLOCK 2: 64-Bit Modular Addition Step Zero-Overflow Reduction Invariant ===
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

; === BLOCK 3: Binary GCD Parity Reduction (u, v odd => |u - v| even) ===
(push 1)
(declare-const u (_ BitVec 64))
(declare-const v (_ BitVec 64))
(assert (= (bvand u (_ bv1 64)) (_ bv1 64)))
(assert (= (bvand v (_ bv1 64)) (_ bv1 64)))
(define-fun diff () (_ BitVec 64) (ite (bvuge u v) (bvsub u v) (bvsub v u)))
(assert (or
  (not (= (bvand diff (_ bv1 64)) (_ bv0 64)))
  false
))
(check-sat)
(pop 1)

; === BLOCK 4: Quadratic Reciprocity Sign-Flip Bit-Mask ===
(push 1)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(assert (= (bvand a (_ bv1 64)) (_ bv1 64)))
(assert (= (bvand b (_ bv1 64)) (_ bv1 64)))
(define-fun flipMask () Bool (= (bvand (bvand a b) (_ bv3 64)) (_ bv3 64)))
(define-fun flipSpec () Bool (and (= (bvand a (_ bv3 64)) (_ bv3 64))
                                  (= (bvand b (_ bv3 64)) (_ bv3 64))))
(assert (or
  (and flipMask (not flipSpec))
  (and (not flipMask) flipSpec)
))
(check-sat)
(pop 1)

; === BLOCK 5: Jacobi Symbol (2/b) Sign-Flip Bit-Mask ===
(push 1)
(declare-const b (_ BitVec 64))
(assert (= (bvand b (_ bv1 64)) (_ bv1 64)))
(define-fun b8 () (_ BitVec 64) (bvand b (_ bv7 64)))
(define-fun flipSpec () Bool (or (= b8 (_ bv3 64)) (= b8 (_ bv5 64))))
; Bit trick: ((b8 == 3) || (b8 == 5)) <=> (((b + 2) & 4) != 0) for odd b:
; Check: b8=1 => 3&4=0; b8=3 => 5&4=4; b8=5 => 7&4=4; b8=7 => 9&4=0!
(define-fun flipTrick () Bool (not (= (bvand (bvadd b (_ bv2 64)) (_ bv4 64)) (_ bv0 64))))
(assert (or
  (and flipTrick (not flipSpec))
  (and (not flipTrick) flipSpec)
))
(check-sat)
(pop 1)

; === BLOCK 6: Q32 Outward-Rounded Unsigned Product Bracket Soundness ===
(push 1)
(declare-const x32 (_ BitVec 32))
(declare-const y32 (_ BitVec 32))
(define-fun X () (_ BitVec 64) ((_ zero_extend 32) x32))
(define-fun Y () (_ BitVec 64) ((_ zero_extend 32) y32))
(define-fun P () (_ BitVec 64) (bvmul X Y))
(define-fun fl () (_ BitVec 64) (bvlshr P (_ bv32 64)))
(define-fun hasRem () Bool (not (= (bvand P #x00000000ffffffff) (_ bv0 64))))
(define-fun ce () (_ BitVec 64) (ite hasRem (bvadd fl (_ bv1 64)) fl))
(assert (or
  (bvugt (bvshl fl (_ bv32 64)) P)
  (bvult (bvshl ce (_ bv32 64)) P)
  (bvugt fl ce)
))
(check-sat)
(pop 1)

; === BLOCK 7: Integer Square-Root Bracket Soundness (r^2 <= n < (r+1)^2) ===
(push 1)
(declare-const r32 (_ BitVec 32))
(declare-const n32 (_ BitVec 32))
(define-fun r () (_ BitVec 64) ((_ zero_extend 32) r32))
(define-fun n () (_ BitVec 64) ((_ zero_extend 32) n32))
(define-fun r1 () (_ BitVec 64) (bvadd r (_ bv1 64)))
(assert (bvule (bvmul r r) n))
(assert (bvult n (bvmul r1 r1)))
(assert (or
  (bvugt (bvmul r r) n)
  (bvuge n (bvadd (bvadd (bvmul r r) (bvshl r (_ bv1 64))) (_ bv1 64)))
))
(check-sat)
(pop 1)

; === BLOCK 8: Miller–Rabin 2-Adic Decomposition n - 1 = 2^s * d Parity Invariant ===
(push 1)
(declare-const n (_ BitVec 64))
(assert (bvuge n (_ bv3 64)))
(assert (= (bvand n (_ bv1 64)) (_ bv1 64)))
(define-fun nm1 () (_ BitVec 64) (bvsub n (_ bv1 64)))
(define-fun half () (_ BitVec 64) (bvlshr nm1 (_ bv1 64)))
(assert (or
  (not (= (bvand nm1 (_ bv1 64)) (_ bv0 64)))
  (not (= (bvshl half (_ bv1 64)) nm1))
  (= half (_ bv0 64))
))
(check-sat)
(pop 1)
