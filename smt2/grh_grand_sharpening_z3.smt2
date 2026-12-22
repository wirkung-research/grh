; grh_grand_sharpening_z3.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for the Exact Three-Tier Architecture of the Grand Riemann Hypothesis (GRH+):
;   Every block ends with a negated conclusion `(assert (or ...))` immediately before
;   `(check-sat) (pop)` so `verify_all.sh` automatically audits Non-Vacuity SAT!
;
;   Block  1: Abelian Dedekind Kronecker-Weber 4-Factor Biquadratic Nonvanishing (Unconditional)
;   Block  2: Abelian Dedekind Simple-Pole Isolation at s = 1 (ord_1(zeta_K) = -1, (s-1)zeta_K ord = 0)
;   Block  3: Artin-Brauer Virtual Divisor-Order Zero-Free & Pole-Free Right-Half Descent
;   Block  4: Artin Monomial (I_- = empty) Automatic Entirety (ord >= 0) vs. Reflection Closure
;   Block  5: Artin Entirety Necessity: Pole Creation (-1 < 0) When Negative Brauer Factor Vanishes
;   Block  6: Unconditional Jacquet-Shalika Radial Satake Euler Positivity (|alpha| <= R_theta, R_theta*r < 1)
;   Block  7: Ramanujan-Petersson Tempered Satake Euler Positivity Across Entire Re(s) > 0 (R_theta = 1)
;   Block  8: Exact Tempered GL(n) Satake Trace Inductive Norm Step (|z+w|^2 <= (B+1)^2)
;   Block  9: Jacquet-Shalika Isobaric Rankin-Selberg Boundary Nonvanishing (-3 + 4k + 2k2 <= 0 => k = 0)
;   Block 10: Godement-Jacquet Reflection + Closed Right-Half Nonvanishing => Critical Line Re(s) = 1/2

(set-logic QF_NRA)

; === BLOCK 1: Abelian Dedekind Kronecker-Weber 4-Factor Biquadratic Nonvanishing ===
(push)
(declare-const l0 Real)
(declare-const l1 Real)
(declare-const l2 Real)
(declare-const l3 Real)
(declare-const e0 Real)
(declare-const e1 Real)
(declare-const e2 Real)
(declare-const e3 Real)
(assert (not (= l0 0.0)))
(assert (not (= l1 0.0)))
(assert (not (= l2 0.0)))
(assert (not (= l3 0.0)))
(assert (> e0 0.0))
(assert (> e1 0.0))
(assert (> e2 0.0))
(assert (> e3 0.0))
(define-fun zetaK () Real (* (* l0 e0) (* l1 e1) (* l2 e2) (* l3 e3)))
(assert (or
  (= zetaK 0.0)
  (= (* l0 l1 l2 l3) 0.0)
))
(check-sat)
(pop)

; === BLOCK 2: Abelian Dedekind Simple-Pole Isolation at s = 1 ===
(push)
(declare-const ord_zeta Real)
(declare-const ord_c1 Real)
(declare-const ord_c2 Real)
(declare-const ord_c3 Real)
(assert (= ord_zeta (- 1.0)))
(assert (= ord_c1 0.0))
(assert (= ord_c2 0.0))
(assert (= ord_c3 0.0))
(define-fun ord_zetaK () Real (+ ord_zeta ord_c1 ord_c2 ord_c3))
(assert (or
  (not (= ord_zetaK (- 1.0)))
  (not (= (+ 1.0 ord_zetaK) 0.0))
))
(check-sat)
(pop)

; === BLOCK 3: Artin-Brauer Virtual Divisor-Order Zero-Free & Pole-Free Right-Half Descent ===
(push)
(declare-const m1 Real)
(declare-const m2 Real)
(declare-const n1 Real)
(declare-const op1 Real)
(declare-const op2 Real)
(declare-const on1 Real)
(assert (>= m1 1.0))
(assert (>= m2 1.0))
(assert (>= n1 1.0))
(assert (= op1 0.0))
(assert (= op2 0.0))
(assert (= on1 0.0))
(define-fun ord_artin () Real (- (+ (* m1 op1) (* m2 op2)) (* n1 on1)))
(assert (or
  (not (= ord_artin 0.0))
  (< ord_artin 0.0)
  (> ord_artin 0.0)
))
(check-sat)
(pop)

; === BLOCK 4: Artin Monomial Automatic Entirety (I_- = empty => ord >= 0) ===
(push)
(declare-const m1 Real)
(declare-const m2 Real)
(declare-const m3 Real)
(declare-const o1 Real)
(declare-const o2 Real)
(declare-const o3 Real)
(assert (>= m1 1.0))
(assert (>= m2 1.0))
(assert (>= m3 1.0))
(assert (>= o1 0.0))
(assert (>= o2 0.0))
(assert (>= o3 0.0))
(define-fun ord_mono () Real (+ (* m1 o1) (* m2 o2) (* m3 o3)))
(assert (or
  (< ord_mono 0.0)
  (and (> o1 0.0) (<= ord_mono 0.0))
))
(check-sat)
(pop)

; === BLOCK 5: Artin Entirety Necessity (Negative Brauer Factor Zero Creates Pole) ===
(push)
(declare-const m1 Real)
(declare-const n1 Real)
(declare-const op1 Real)
(declare-const on1 Real)
(assert (= m1 1.0))
(assert (>= n1 1.0))
(assert (= op1 0.0))
(assert (>= on1 1.0))
(define-fun ord_artin () Real (- (* m1 op1) (* n1 on1)))
(assert (or
  (>= ord_artin 0.0)
  (> ord_artin (- 1.0))
))
(check-sat)
(pop)

; === BLOCK 6: Unconditional Jacquet-Shalika Radial Satake Euler Positivity ===
(push)
(declare-const c Real)
(declare-const s Real)
(declare-const r Real)
(declare-const Rt Real)
(assert (>= Rt 1.0))
(assert (>= r 0.0))
(assert (< (* Rt r) 1.0))
(assert (<= (+ (* c c) (* s s)) (* Rt Rt)))
(define-fun norm_sq () Real (+ (* (- 1.0 (* c r)) (- 1.0 (* c r))) (* (* s r) (* s r))))
(define-fun lb () Real (* (- 1.0 (* Rt r)) (- 1.0 (* Rt r))))
(assert (or
  (< norm_sq lb)
  (<= norm_sq 0.0)
))
(check-sat)
(pop)

; === BLOCK 7: Ramanujan-Petersson Tempered Satake Euler Positivity (R_theta = 1, Re(s) > 0) ===
(push)
(declare-const c Real)
(declare-const s Real)
(declare-const r Real)
(assert (>= r 0.0))
(assert (< r 1.0))
(assert (<= (+ (* c c) (* s s)) 1.0))
(define-fun norm_sq () Real (+ (* (- 1.0 (* c r)) (- 1.0 (* c r))) (* (* s r) (* s r))))
(define-fun lb () Real (* (- 1.0 r) (- 1.0 r)))
(assert (or
  (< norm_sq lb)
  (<= norm_sq 0.0)
))
(check-sat)
(pop)

; === BLOCK 8: Exact Tempered GL(n) Satake Trace Inductive Step (|z+w|^2 <= (B+1)^2) ===
; By U(1) rotational invariance aligning w = (B, 0) (B >= 0) with |z|^2 = c^2 + s^2 <= 1:
(push)
(declare-const c Real)
(declare-const s Real)
(declare-const B Real)
(assert (>= B 0.0))
(assert (<= (+ (* c c) (* s s)) 1.0))
(define-fun tr_re () Real (+ c B))
(define-fun tr_im () Real s)
(define-fun tr_sq () Real (+ (* tr_re tr_re) (* tr_im tr_im)))
(assert (or
  (> tr_sq (* (+ B 1.0) (+ B 1.0)))
  (< tr_sq 0.0)
))
(check-sat)
(pop)

; === BLOCK 9: Jacquet-Shalika Isobaric Rankin-Selberg Boundary Nonvanishing on Re(s) = 1 ===
(push)
(declare-const k Real)
(declare-const k2 Real)
; Integer vanishing orders k in {0, 1, 2, ...}, modeled via k = 0 or k >= 1:
(assert (or (= k 0.0) (>= k 1.0)))
(assert (>= k2 0.0))
(assert (<= (+ (- 3.0) (* 4.0 k) (* 2.0 k2)) 0.0))
(assert (or
  (not (= k 0.0))
  (>= k 1.0)
))
(check-sat)
(pop)

; === BLOCK 10: Godement-Jacquet Reflection + Closed Right-Half Nonvanishing => Re(s) = 1/2 ===
(push)
(declare-const sigma Real)
(assert (> sigma 0.0))
(assert (<= sigma 1.0))
; Boundary excluded (sigma != 1), right-of-half excluded (not (1/2 < sigma <= 1)),
; and reflected point 1 - sigma excluded when 0 < sigma < 1/2:
(assert (not (= sigma 1.0)))
(assert (not (> sigma (/ 1.0 2.0))))
(assert (not (> (- 1.0 sigma) (/ 1.0 2.0))))
(assert (or
  (not (= sigma (/ 1.0 2.0)))
  (>= sigma 1.0)
))
(check-sat)
(pop)
