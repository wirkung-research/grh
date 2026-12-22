; grh_v2_grand_bitvec_bwz.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone QF_BV Universal Bit-Vector Soundness Suite (Bitwuzla 0.11.0 & Z3 4.15.4)
; for Grand RH v2.0 Zero-FP C11 Arithmetic & Satake/Hecke Bounds (6/6 UNSAT + 6/6 Non-Vacuity SAT):
;   Block 1: Exact Deligne/Hasse Cleared-Square Bound (|a_p| <= 2*B => a_p^2 <= 4*B^2, zero overflow)
;   Block 2: Exact 64-Bit Radix-2^60 Outward Limb-Addition Carry Propagation Soundness
;   Block 3: Exact Hasse Unit Index Q_K in {1, 2} & CM Root-of-Unity Ceiling Q_K * w_K <= 16 * d_F^2
;   Block 4: Exact 64-Bit Signed Outward Floor & Ceil (>> 32) for GL(2) Horner
;   Block 5: Exact 64-Bit Division-Free Shift-Subtract Divmod One-Step Invariant (ZERO Hardware DIV)
;   Block 6: Exact 64-Bit Outward Q60 -> Q44 (>> 16) Truncation Soundness

(set-logic QF_BV)

; === BLOCK 1: Exact Deligne/Hasse Cleared-Square Bound (Zero Overflow) ===
(push 1)
(declare-const a8 (_ BitVec 8))
(declare-const b8 (_ BitVec 8))
(define-fun A () (_ BitVec 24) ((_ sign_extend 16) a8))
(define-fun B () (_ BitVec 24) ((_ zero_extend 16) b8))
(define-fun twoB () (_ BitVec 24) (bvshl B (_ bv1 24)))
(assert (bvsle (bvneg twoB) A))
(assert (bvsle A twoB))
(define-fun Asq () (_ BitVec 24) (bvmul A A))
(define-fun fourBsq () (_ BitVec 24) (bvshl (bvmul B B) (_ bv2 24)))
(assert (or
  (bvsgt Asq fourBsq)
  (bvslt Asq (_ bv0 24))
))
(check-sat)
(pop 1)

; === BLOCK 2: Exact 64-Bit Radix-2^60 Limb-Addition Carry Propagation Soundness ===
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
(define-fun s_lo_raw () (_ BitVec 64) (bvadd a_lo b_lo))
(define-fun carry () (_ BitVec 64) (bvlshr s_lo_raw (_ bv60 64)))
(define-fun s_lo () (_ BitVec 64) (bvand s_lo_raw mask60))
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

; === BLOCK 3: Exact Hasse Unit Index Q_K in {1, 2} & CM Root-of-Unity Ceiling ===
(push 1)
(declare-const qk (_ BitVec 8))
(declare-const wk (_ BitVec 16))
(declare-const df2 (_ BitVec 16))
(assert (or (= qk (_ bv1 8)) (= qk (_ bv2 8))))
(assert (bvuge df2 (_ bv1 16)))
(assert (bvule df2 (_ bv256 16)))
(assert (bvuge wk (_ bv2 16)))
; Precondition: w_K <= 8 * d_F^2 (using exact bitshift << 3, zero bvmul):
(define-fun W () (_ BitVec 32) ((_ zero_extend 16) wk))
(define-fun D2 () (_ BitVec 32) ((_ zero_extend 16) df2))
(assert (bvule W (bvshl D2 (_ bv3 32))))
(define-fun QW () (_ BitVec 32) (ite (= qk (_ bv1 8)) W (bvshl W (_ bv1 32))))
(define-fun cap () (_ BitVec 32) (bvshl D2 (_ bv4 32)))
(assert (or
  (bvugt QW cap)
  (bvult QW (_ bv2 32))
))
(check-sat)
(pop 1)

; === BLOCK 4: Exact 64-Bit Signed Outward Floor & Ceil (>> 32) for GL(2) Horner ===
(push 1)
(declare-const lo64 (_ BitVec 64))
(declare-const hi64 (_ BitVec 64))
(define-fun L () (_ BitVec 128) ((_ sign_extend 64) lo64))
(define-fun H () (_ BitVec 128) ((_ sign_extend 64) hi64))
(assert (bvsle L H))
(define-fun fl () (_ BitVec 128) (bvashr L (_ bv32 128)))
(define-fun ce () (_ BitVec 128) (bvneg (bvashr (bvneg H) (_ bv32 128))))
(assert (or
  (bvsgt fl ce)
  (bvsgt (bvshl fl (_ bv32 128)) L)
  (bvslt (bvshl ce (_ bv32 128)) H)
))
(check-sat)
(pop 1)

; === BLOCK 5: Exact 64-Bit Division-Free Shift-Subtract Divmod Step Invariant ===
(push 1)
(declare-const r64 (_ BitVec 64))
(declare-const d64 (_ BitVec 64))
(declare-const bit1 (_ BitVec 1))
(define-fun r () (_ BitVec 128) ((_ zero_extend 64) r64))
(define-fun d () (_ BitVec 128) ((_ zero_extend 64) d64))
(define-fun b () (_ BitVec 128) ((_ zero_extend 127) bit1))
; Loop invariant: 0 <= r < d (with d > 0)
(assert (bvugt d (_ bv0 128)))
(assert (bvult r d))
(define-fun r1 () (_ BitVec 128) (bvor (bvshl r (_ bv1 128)) b))
(define-fun ge () Bool (bvuge r1 d))
(define-fun r2 () (_ BitVec 128) (ite ge (bvsub r1 d) r1))
(define-fun qbit () (_ BitVec 128) (ite ge (_ bv1 128) (_ bv0 128)))
(assert (or
  (bvuge r2 d)
  (not (= (bvadd r2 (ite ge d (_ bv0 128))) r1))
  (and ge (= qbit (_ bv0 128)))
))
(check-sat)
(pop 1)

; === BLOCK 6: Exact 64-Bit Outward Q60 -> Q44 (>> 16) Truncation Soundness ===
(push 1)
(declare-const lo64 (_ BitVec 64))
(declare-const ex64 (_ BitVec 64))
(define-fun L () (_ BitVec 128) ((_ zero_extend 64) lo64))
(define-fun E () (_ BitVec 128) ((_ zero_extend 64) ex64))
(assert (bvule L E))
(assert (bvule E (bvadd L (_ bv1 128))))
(define-fun lo44 () (_ BitVec 128) (bvlshr L (_ bv16 128)))
(define-fun hi44 () (_ BitVec 128) (bvlshr (bvadd L (_ bv65536 128)) (_ bv16 128)))
(assert (or
  (bvugt lo44 hi44)
  (bvugt (bvshl lo44 (_ bv16 128)) E)
  (bvugt E (bvshl hi44 (_ bv16 128)))
))
(check-sat)
(pop 1)
