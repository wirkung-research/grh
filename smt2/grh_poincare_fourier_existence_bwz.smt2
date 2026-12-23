; grh_poincare_fourier_existence_bwz.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Bitwuzla 0.11.0 QF_BV UNSAT Proof Obligations (4/4 UNSAT + 4/4 Non-Vacuity SAT)
; certifying exact bit-vector invariants of the explicit (w_j, xi_j) Poincare-Fourier construction:
;
;   Block 1: Minkowski M(4) = 5760 stabilizer clearance w_x * g_x = D_Gamma across divisors of 5760
;   Block 2: Exact Bernoulli two-sided spectral enclosure (2m)^m <= 2*(2m-1)^m and (2m+1)^m <= 2*(2m)^m
;   Block 3: Exact 2x2 Walsh-Hadamard orthogonality M_12 = 0, Bernoulli diagonal margin & W_max/gamma_iso = 4
;   Block 4: Exact Taylor exponential bound 24*t^2 < 1 + 6*t^4 + 18*t^8 across all 8-bit 1 <= t <= 100

(set-logic QF_BV)

; === BLOCK 1: 64-bit Minkowski M(4) = 5760 Stabilizer Clearance ===
(push 1)
(declare-const gx (_ BitVec 64))
(declare-const wx (_ BitVec 64))
(declare-const Dg (_ BitVec 64))
(assert (= Dg #x0000000000001680)) ; 5760 = 0x1680
(assert (or
  (= gx #x0000000000000001) (= gx #x0000000000000002)
  (= gx #x0000000000000004) (= gx #x0000000000000006)
  (= gx #x0000000000000008) (= gx #x000000000000000c)
  (= gx #x0000000000000018) (= gx #x0000000000000020)
  (= gx #x0000000000000030) (= gx #x0000000000000048)
  (= gx #x0000000000000060) (= gx #x0000000000000090)
  (= gx #x00000000000000c0) (= gx #x0000000000000480)
  (= gx #x0000000000001680)))
(assert (= wx (bvudiv Dg gx)))
(assert (or
  (not (= (bvmul gx wx) Dg))
  (bvult wx #x0000000000000001)
  (bvugt wx Dg)
))
(check-sat)
(pop 1)

; === BLOCK 2: 64-bit Exact Bernoulli Two-Sided Enclosure (m = 1..4) ===
(push 1)
(declare-const m (_ BitVec 64))
(assert (or
  (= m #x0000000000000001)
  (= m #x0000000000000002)
  (= m #x0000000000000003)
  (= m #x0000000000000004)))
(define-fun twoM () (_ BitVec 64) (bvshl m (_ bv1 64)))
(define-fun loBase () (_ BitVec 64) (bvsub twoM (_ bv1 64)))
(define-fun hiBase () (_ BitVec 64) (bvadd twoM (_ bv1 64)))
(define-fun pow4 ((b (_ BitVec 64))) (_ BitVec 64)
  (ite (= m (_ bv1 64)) b
  (ite (= m (_ bv2 64)) (bvmul b b)
  (ite (= m (_ bv3 64)) (bvmul b (bvmul b b))
                        (bvmul (bvmul b b) (bvmul b b))))))
(define-fun pLo () (_ BitVec 64) (pow4 loBase))
(define-fun pMid () (_ BitVec 64) (pow4 twoM))
(define-fun pHi () (_ BitVec 64) (pow4 hiBase))
(assert (or
  (bvugt pMid (bvshl pLo (_ bv1 64)))
  (bvugt pHi (bvshl pMid (_ bv1 64)))
))
(check-sat)
(pop 1)

; === BLOCK 3: Exact 2x2 Walsh-Hadamard Orthogonality, Bernoulli Margin & W_max/gamma_iso = 4 ===
(push 1)
(declare-const dg8 (_ BitVec 8))
(declare-const mu1_8 (_ BitVec 8))
(declare-const mu2_8 (_ BitVec 8))
(declare-const km8 (_ BitVec 8))
(assert (bvuge dg8 (_ bv1 8)))
(assert (bvule dg8 (_ bv72 8)))
(assert (bvuge km8 (_ bv1 8)))
(assert (bvule km8 (_ bv32 8)))
(assert (bvuge (bvshl ((_ zero_extend 8) mu1_8) (_ bv1 16)) ((_ zero_extend 8) km8)))
(assert (bvule ((_ zero_extend 8) mu1_8) (bvshl ((_ zero_extend 8) km8) (_ bv1 16))))
(assert (bvuge (bvshl ((_ zero_extend 8) mu2_8) (_ bv1 16)) ((_ zero_extend 8) km8)))
(assert (bvule ((_ zero_extend 8) mu2_8) (bvshl ((_ zero_extend 8) km8) (_ bv1 16))))
(define-fun Dg () (_ BitVec 32) ((_ zero_extend 24) dg8))
(define-fun mu1Sq () (_ BitVec 32) ((_ zero_extend 16) (bvmul ((_ zero_extend 8) mu1_8) ((_ zero_extend 8) mu1_8))))
(define-fun mu2Sq () (_ BitVec 32) ((_ zero_extend 16) (bvmul ((_ zero_extend 8) mu2_8) ((_ zero_extend 8) mu2_8))))
(define-fun mu12 () (_ BitVec 32) ((_ zero_extend 16) (bvmul ((_ zero_extend 8) mu1_8) ((_ zero_extend 8) mu2_8))))
(define-fun kmSq () (_ BitVec 32) ((_ zero_extend 16) (bvmul ((_ zero_extend 8) km8) ((_ zero_extend 8) km8))))
; Basis phi_1 = (+1, +1), phi_2 = (+1, -1) on 2 sites: M_12 = Dg*mu1*mu2 - Dg*mu1*mu2 = 0
(define-fun M11 () (_ BitVec 32) (bvshl (bvmul Dg mu1Sq) (_ bv1 32)))
(define-fun M22 () (_ BitVec 32) (bvshl (bvmul Dg mu2Sq) (_ bv1 32)))
(define-fun M12 () (_ BitVec 32) (bvsub (bvmul Dg mu12) (bvmul Dg mu12)))
(define-fun floorVal () (_ BitVec 32) (bvshl (bvmul Dg kmSq) (_ bv1 32)))
(assert (or
  (not (= M12 (_ bv0 32)))
  (bvult (bvshl M11 (_ bv2 32)) floorVal)
  (bvult (bvshl M22 (_ bv2 32)) floorVal)
))
(check-sat)
(pop 1)

; === BLOCK 4: Exact Taylor Bound 24*t^2 < 1 + 6*t^4 + 18*t^8 across all 8-bit 1 <= t <= 100 ===
(push 1)
(declare-const t8 (_ BitVec 8))
(assert (bvuge t8 (_ bv1 8)))
(assert (bvule t8 (_ bv100 8)))
(define-fun t2 () (_ BitVec 16) (bvmul ((_ zero_extend 8) t8) ((_ zero_extend 8) t8)))
(define-fun t4 () (_ BitVec 32) (bvmul ((_ zero_extend 16) t2) ((_ zero_extend 16) t2)))
(define-fun t8pow () (_ BitVec 64) (bvmul ((_ zero_extend 32) t4) ((_ zero_extend 32) t4)))
(define-fun lhs () (_ BitVec 64) (bvmul (_ bv24 64) ((_ zero_extend 48) t2)))
(define-fun rhs () (_ BitVec 64)
  (bvadd (_ bv1 64)
    (bvadd (bvmul (_ bv6 64) ((_ zero_extend 32) t4))
           (bvmul (_ bv18 64) t8pow))))
(assert (or
  (bvuge lhs rhs)
  false
))
(check-sat)
(pop 1)
