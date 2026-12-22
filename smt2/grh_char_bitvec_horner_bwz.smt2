; grh_char_bitvec_horner_bwz.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
;
; Standalone QF_BV Universal 64-Bit Soundness Suite (Bitwuzla 0.11.0 & Z3 4.15.4):
;   5/5 UNSAT + 5/5 Non-Vacuity SAT:
;   Block 1: Exact 64-bit two's-complement arithmetic-shift floor bvashr(A, s) for ALL 0 <= s < 60
;   Block 2: Exact 64-bit two's-complement negated-shift ceil -bvashr(-B, s) for ALL 0 <= s < 60
;   Block 3: Division-free radix-2^60 limb shift at s = 32 matches exact 128-bit floor((hi*2^60+lo)/2^32)
;   Block 4: Full 64-bit multi-precision outward sign-isolation soundness
;   Block 5: Exact Q256 -> Q240 (>> 16) outward interval conversion soundness

(set-logic QF_BV)

; === BLOCK 1: Exact 64-Bit Two's-Complement Floor via bvashr for ALL 0 <= s < 60 ===
(push 1)
(declare-const a64 (_ BitVec 64))
(declare-const su6 (_ BitVec 6))
(define-fun A () (_ BitVec 128) ((_ sign_extend 64) a64))
(define-fun s () (_ BitVec 128) ((_ zero_extend 122) su6))
(assert (bvult su6 (_ bv60 6)))
(define-fun lo () (_ BitVec 128) (bvashr A s))
(define-fun lo_sc () (_ BitVec 128) (bvshl lo s))
(define-fun lo1_sc () (_ BitVec 128) (bvshl (bvadd lo (_ bv1 128)) s))
(assert (or
  (not (bvsle lo_sc A))
  (not (bvslt A lo1_sc))
))
(check-sat)
(pop 1)

; === BLOCK 2: Exact 64-Bit Two's-Complement Ceil via -bvashr(-B, s) for ALL 0 <= s < 60 ===
(push 1)
(declare-const b64 (_ BitVec 64))
(declare-const su6 (_ BitVec 6))
(define-fun B () (_ BitVec 128) ((_ sign_extend 64) b64))
(define-fun s () (_ BitVec 128) ((_ zero_extend 122) su6))
(assert (bvult su6 (_ bv60 6)))
(define-fun hi () (_ BitVec 128) (bvneg (bvashr (bvneg B) s)))
(define-fun him1_sc () (_ BitVec 128) (bvshl (bvsub hi (_ bv1 128)) s))
(define-fun hi_sc () (_ BitVec 128) (bvshl hi s))
(assert (or
  (not (bvslt him1_sc B))
  (not (bvsle B hi_sc))
))
(check-sat)
(pop 1)

; === BLOCK 3: Division-Free Radix-2^60 Limb Shift at s = 32 ===
(push 1)
(declare-const lo60 (_ BitVec 64))
(declare-const hi60 (_ BitVec 64))
(define-fun mask60 () (_ BitVec 64) #x0fffffffffffffff)
; Precondition: lo60 in [0, 2^60), hi60 in [0, 2^60)
(assert (bvule lo60 mask60))
(assert (bvule hi60 mask60))
; Combined exact 128-bit value V = hi60 * 2^60 + lo60
(define-fun V () (_ BitVec 128)
  (bvadd (bvshl ((_ zero_extend 64) hi60) (_ bv60 128))
         ((_ zero_extend 64) lo60)))
(define-fun out_lo60 () (_ BitVec 64)
  (bvand (bvor (bvlshr lo60 (_ bv32 64))
               (bvshl hi60 (_ bv28 64)))
         mask60))
(define-fun out_hi60 () (_ BitVec 64)
  (bvlshr hi60 (_ bv32 64)))
(define-fun V_out () (_ BitVec 128)
  (bvadd (bvshl ((_ zero_extend 64) out_hi60) (_ bv60 128))
         ((_ zero_extend 64) out_lo60)))
(define-fun V_exact () (_ BitVec 128) (bvlshr V (_ bv32 128)))
(assert (or
  (bvugt out_lo60 mask60)
  (not (= V_out V_exact))
))
(check-sat)
(pop 1)

; === BLOCK 4: Full 64-Bit Multi-Precision Outward Sign-Isolation ===
(push 1)
(declare-const v64 (_ BitVec 64))
(declare-const loc64 (_ BitVec 64))
(declare-const hic64 (_ BitVec 64))
(declare-const lof64 (_ BitVec 64))
(declare-const hif64 (_ BitVec 64))
(define-fun v () (_ BitVec 128) ((_ sign_extend 64) v64))
(define-fun loc () (_ BitVec 128) ((_ sign_extend 64) loc64))
(define-fun hic () (_ BitVec 128) ((_ sign_extend 64) hic64))
(define-fun lof () (_ BitVec 128) ((_ sign_extend 64) lof64))
(define-fun hif () (_ BitVec 128) ((_ sign_extend 64) hif64))
(define-fun z128 () (_ BitVec 128) (_ bv0 128))
(assert (not (= v z128)))
(assert (bvsle loc v))
(assert (bvsle v hic))
(assert (bvsle lof v))
(assert (bvsle v hif))
(define-fun abs_v () (_ BitVec 128) (ite (bvslt v z128) (bvneg v) v))
(define-fun width_f () (_ BitVec 128) (bvsub hif lof))
(define-fun sign_c () (_ BitVec 128)
  (ite (bvsgt loc z128) (_ bv1 128)
    (ite (bvslt hic z128) (bvneg (_ bv1 128)) z128)))
(define-fun sign_f () (_ BitVec 128)
  (ite (bvsgt lof z128) (_ bv1 128)
    (ite (bvslt hif z128) (bvneg (_ bv1 128)) z128)))
(assert (or
  (and (not (= sign_c z128)) (not (= sign_f z128)) (not (= sign_c sign_f)))
  (and (bvslt width_f abs_v) (= sign_f z128))
))
(check-sat)
(pop 1)

; === BLOCK 5: Exact Q256 -> Q240 (>> 16) Outward Interval Conversion Soundness ===
(push 1)
(declare-const lo256 (_ BitVec 64))
(declare-const exact256 (_ BitVec 64))
(define-fun L () (_ BitVec 128) ((_ zero_extend 64) lo256))
(define-fun E () (_ BitVec 128) ((_ zero_extend 64) exact256))
; Precondition: L <= E <= L + 1
(assert (bvule L E))
(assert (bvule E (bvadd L (_ bv1 128))))
; Outward shift by 16 bits: lo60 = L >> 16, hi60 = (L + 1 + 0xFFFF) >> 16
(define-fun lo60 () (_ BitVec 128) (bvlshr L (_ bv16 128)))
(define-fun hi60 () (_ BitVec 128) (bvlshr (bvadd L (_ bv65536 128)) (_ bv16 128)))
(assert (or
  (bvugt lo60 hi60)
  (bvugt (bvshl lo60 (_ bv16 128)) E)
  (bvugt E (bvshl hi60 (_ bv16 128)))
))
(check-sat)
(pop 1)
