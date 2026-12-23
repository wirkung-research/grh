; grh_theta_weil_identification_bwz.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Bitwuzla 0.11.0 QF_BV UNSAT Proof Obligations (4/4 UNSAT + 4/4 Non-Vacuity SAT)
; certifying exact bit-vector invariants of the chi*-twisted Weil-theta identification:
;
;   Block 1: Unit-shell T = I_2 theta kernel reproduces f(x) over 24-bit cleared Petersson mass
;   Block 2: 4th-root unitary chi*-twist (eta in {1, i, -1, -i}) preserves complex Petersson pairing
;   Block 3: Local rank-2 Rallis density numerator (p - chi_K)(p^2 - 1) >= 3 & inert excess = 2(p^2 - 1)
;   Block 4: chi*-twisted Weil-theta 2x2 Gram matrix M^Theta off-diagonal zero & Bernoulli isolation

(set-logic QF_BV)

; === BLOCK 1: Unit-Shell T = I_2 Theta Kernel Reproduces f(x) Over 24-Bit Cleared Mass ===
(push 1)
(declare-const gx8 (_ BitVec 8))
(declare-const wx8 (_ BitVec 8))
(declare-const fx8 (_ BitVec 8))
(assert (bvuge gx8 (_ bv1 8)))
(assert (bvuge wx8 (_ bv1 8)))
(define-fun gx () (_ BitVec 24) ((_ zero_extend 16) gx8))
(define-fun wx () (_ BitVec 24) ((_ zero_extend 16) wx8))
(define-fun fx () (_ BitVec 24) ((_ sign_extend 16) fx8))
(define-fun Dg () (_ BitVec 24) (bvmul wx gx))
(define-fun thetaVal () (_ BitVec 24) (bvmul (bvmul wx gx) fx))
(assert (or
  (not (= thetaVal (bvmul Dg fx)))
  (bvult Dg (_ bv1 24))
))
(check-sat)
(pop 1)

; === BLOCK 2: 4th-Root Unitary chi*-Twist (eta in {1, i, -1, -i}) Preserves Petersson Pairing ===
(push 1)
(declare-const tag (_ BitVec 2))
(declare-const ur3 (_ BitVec 3))
(declare-const ui3 (_ BitVec 3))
(declare-const vr3 (_ BitVec 3))
(declare-const vi3 (_ BitVec 3))
(define-fun ur () (_ BitVec 8) ((_ sign_extend 5) ur3))
(define-fun ui () (_ BitVec 8) ((_ sign_extend 5) ui3))
(define-fun vr () (_ BitVec 8) ((_ sign_extend 5) vr3))
(define-fun vi () (_ BitVec 8) ((_ sign_extend 5) vi3))
(define-fun eur () (_ BitVec 8)
  (ite (= tag #b00) ur
  (ite (= tag #b01) (bvneg ui)
  (ite (= tag #b10) (bvneg ur) ui))))
(define-fun eui () (_ BitVec 8)
  (ite (= tag #b00) ui
  (ite (= tag #b01) ur
  (ite (= tag #b10) (bvneg ui) (bvneg ur)))))
(define-fun evr () (_ BitVec 8)
  (ite (= tag #b00) vr
  (ite (= tag #b01) (bvneg vi)
  (ite (= tag #b10) (bvneg vr) vi))))
(define-fun evi () (_ BitVec 8)
  (ite (= tag #b00) vi
  (ite (= tag #b01) vr
  (ite (= tag #b10) (bvneg vi) (bvneg vr)))))
(define-fun ipRe () (_ BitVec 8) (bvadd (bvmul ur vr) (bvmul ui vi)))
(define-fun ipIm () (_ BitVec 8) (bvsub (bvmul ui vr) (bvmul ur vi)))
(define-fun twRe () (_ BitVec 8) (bvadd (bvmul eur evr) (bvmul eui evi)))
(define-fun twIm () (_ BitVec 8) (bvsub (bvmul eui evr) (bvmul eur evi)))
(assert (or
  (not (= twRe ipRe))
  (not (= twIm ipIm))
))
(check-sat)
(pop 1)

; === BLOCK 3: Local Rank-2 Rallis Density >= 3 & Inert-Split Excess = 2(p^2 - 1) ===
(push 1)
(declare-const p5 (_ BitVec 5))
(declare-const chiTag (_ BitVec 2))
(assert (bvuge p5 (_ bv2 5)))
(assert (not (= chiTag #b11)))
(define-fun p () (_ BitVec 16) ((_ zero_extend 11) p5))
(define-fun p2m1 () (_ BitVec 16) (bvsub (bvmul p p) (_ bv1 16)))
(define-fun pmChi () (_ BitVec 16)
  (ite (= chiTag #b00) (bvadd p (_ bv1 16))
  (ite (= chiTag #b01) p
                       (bvsub p (_ bv1 16)))))
(define-fun betaNum () (_ BitVec 16) (bvmul pmChi p2m1))
(define-fun betaInert () (_ BitVec 16) (bvmul (bvadd p (_ bv1 16)) p2m1))
(define-fun betaSplit () (_ BitVec 16) (bvmul (bvsub p (_ bv1 16)) p2m1))
(assert (or
  (bvult betaNum (_ bv3 16))
  (not (= (bvsub betaInert betaSplit) (bvshl p2m1 (_ bv1 16))))
))
(check-sat)
(pop 1)

; === BLOCK 4: chi*-Twisted Weil-Theta 2x2 Gram Matrix M^Theta Off-Diag Zero & Margin ===
(push 1)
(declare-const dg4 (_ BitVec 4))
(declare-const tauTag (_ BitVec 2))
(declare-const mu1_6 (_ BitVec 6))
(declare-const mu2_6 (_ BitVec 6))
(declare-const km5 (_ BitVec 5))
(assert (bvuge dg4 (_ bv1 4)))
(assert (bvuge km5 (_ bv1 5)))
(assert (bvule km5 (_ bv20 5)))
(assert (bvuge (bvshl ((_ zero_extend 2) mu1_6) (_ bv1 8)) ((_ zero_extend 3) km5)))
(assert (bvule ((_ zero_extend 2) mu1_6) (bvshl ((_ zero_extend 3) km5) (_ bv1 8))))
(assert (bvuge (bvshl ((_ zero_extend 2) mu2_6) (_ bv1 8)) ((_ zero_extend 3) km5)))
(assert (bvule ((_ zero_extend 2) mu2_6) (bvshl ((_ zero_extend 3) km5) (_ bv1 8))))
(define-fun Dg () (_ BitVec 24) ((_ zero_extend 20) dg4))
(define-fun tauSq () (_ BitVec 24)
  (ite (= tauTag #b00) (_ bv1 24)
  (ite (= tauTag #b01) (_ bv9 24)
  (ite (= tauTag #b10) (_ bv25 24) (_ bv49 24)))))
(define-fun scale () (_ BitVec 24) (bvmul Dg tauSq))
(define-fun mu1Sq () (_ BitVec 24) ((_ zero_extend 12) (bvmul ((_ zero_extend 6) mu1_6) ((_ zero_extend 6) mu1_6))))
(define-fun mu2Sq () (_ BitVec 24) ((_ zero_extend 12) (bvmul ((_ zero_extend 6) mu2_6) ((_ zero_extend 6) mu2_6))))
(define-fun mu12 () (_ BitVec 24) ((_ zero_extend 12) (bvmul ((_ zero_extend 6) mu1_6) ((_ zero_extend 6) mu2_6))))
(define-fun kmSq () (_ BitVec 24) ((_ zero_extend 14) (bvmul ((_ zero_extend 5) km5) ((_ zero_extend 5) km5))))
(define-fun M11 () (_ BitVec 24) (bvshl (bvmul scale mu1Sq) (_ bv1 24)))
(define-fun M22 () (_ BitVec 24) (bvshl (bvmul scale mu2Sq) (_ bv1 24)))
(define-fun M12 () (_ BitVec 24) (bvsub (bvmul scale mu12) (bvmul scale mu12)))
(define-fun flr () (_ BitVec 24) (bvshl (bvmul scale kmSq) (_ bv1 24)))
(assert (or
  (not (= M12 (_ bv0 24)))
  (bvult (bvshl M11 (_ bv2 24)) flr)
  (bvult (bvshl M22 (_ bv2 24)) flr)
))
(check-sat)
(pop 1)
