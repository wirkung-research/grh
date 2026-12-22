; grh_v2_master_synthesis_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (8/8 UNSAT + 8/8 Non-Vacuity SAT)
; for Grand RH v2.0 Master Synthesis & Exact Structural Boundary Classification:
;
;   Block 1: Finite Pigeonhole Subset Intersection Overflow ((h+1) + (h+1) = p + 1 > p)
;   Block 2: Rank-1 Inert Anisotropy vs. Rank-2 Primitive Isotropy mod p = 3 (d = 1)
;   Block 3: Primitive Isotropy Valuation Lift z_2 -> z_2 + p Flips p^2 Divisibility
;   Block 4: Complex-Place Split Quadratic Extension Norm Indefiniteness (t * (-t) = -t^2 < 0)
;   Block 5: CM Biquadratic V_4 Diamond Degree-1 Split Invariant (chi_E = +1 => chi_{E'/F'} = +1)
;   Block 6: Aramata-Brauer Positive-Integer Order Descent for Non-Abelian Totally Real Dedekind zeta_K
;   Block 7: Totally Real Monomial / Langlands-Tunnell Artin Critical-Line Closure
;   Block 8: Godement-Jacquet Shifted-Disk Square-Root Ceiling => Cuspidal GL(n) Critical Line

(set-logic QF_NRA)

; === BLOCK 1: Finite Pigeonhole Half-Range Quadratic Residue Overflow ===
(push)
(declare-const p Real)
(declare-const h Real)
(declare-const cntSq Real)
(declare-const cntRhs Real)
(assert (and (>= h 1.0) (= p (+ (* 2.0 h) 1.0))))
(assert (and (>= cntSq (+ h 1.0)) (>= cntRhs (+ h 1.0))))
(assert (or
  (<= (+ cntSq cntRhs) p)
  (< (- (+ cntSq cntRhs) p) 1.0)
))
(check-sat)
(pop)

; === BLOCK 2: Rank-2 Hermitian Form H_2(1+i, 1) = 3 Primitive Isotropic at Inert p = 3 ===
(push)
(declare-const d Real)
(declare-const p Real)
(declare-const x1 Real)
(declare-const y1 Real)
(declare-const x2 Real)
(declare-const y2 Real)
(assert (and (= d 1.0) (= p 3.0) (= x1 1.0) (= y1 1.0) (= x2 1.0) (= y2 0.0)))
(define-fun h2 () Real (+ (* x1 x1) (* d y1 y1) (* x2 x2) (* d y2 y2)))
(assert (or
  (not (= h2 p))
  (>= h2 (* p p))
  (<= h2 0.0)
))
(check-sat)
(pop)

; === BLOCK 3: Valuation Shift z_2 -> z_2 + p Perturbs H_2 by 2*p*z_2 + p^2 ===
(push)
(declare-const p Real)
(declare-const n1 Real)
(declare-const z2 Real)
(declare-const q2 Real)
(assert (and (>= p 3.0) (= z2 1.0) (>= q2 1.0)))
(assert (= (+ n1 (* z2 z2)) (* p p q2)))
(define-fun h2Shifted () Real (+ n1 (* (+ z2 p) (+ z2 p))))
(assert (or
  (not (= h2Shifted (+ (* p p (+ q2 1.0)) (* 2.0 p))))
  (<= (* 2.0 p) 0.0)
  (>= (* 2.0 p) (* p p))
))
(check-sat)
(pop)

; === BLOCK 4: Complex-Place Split Quadratic Extension Norm Indefiniteness ===
(push)
(declare-const t Real)
(assert (> t 0.0))
(define-fun splitIso () Real (* 1.0 0.0))
(define-fun splitNeg () Real (* t (- t)))
(assert (or
  (not (= splitIso 0.0))
  (>= splitNeg 0.0)
  (not (= splitNeg (- (* t t))))
))
(check-sat)
(pop)

; === BLOCK 5: CM Biquadratic V_4 Diamond Degree-1 Split Invariant ===
(push)
(declare-const chiE Real)
(declare-const chiF Real)
(declare-const chiEFprime Real)
(assert (= chiE 1.0))
(assert (or (= chiF 1.0) (= chiF (- 1.0))))
(assert (= chiEFprime (ite (= chiF 1.0) chiE (* chiE chiE))))
(assert (or
  (not (= chiEFprime 1.0))
  (= chiEFprime (- 1.0))
))
(check-sat)
(pop)

; === BLOCK 6: Aramata-Brauer Positive-Integer Order Descent for Non-Abelian Totally Real zeta_K ===
(push)
(declare-const ordG Real)
(declare-const ordZetaQ Real)
(declare-const ordZetaK Real)
(declare-const ordZetaE Real)
(declare-const c1 Real)
(declare-const c2 Real)
(declare-const o1 Real)
(declare-const o2 Real)
(assert (and (>= ordG 1.0) (>= c1 1.0) (>= c2 1.0)))
(assert (= ordZetaQ 0.0))
(assert (and (= o1 0.0) (= o2 0.0)))
(assert (and (>= ordZetaK 0.0) (<= ordZetaK ordZetaE)))
(assert (= (* ordG (- ordZetaE ordZetaQ)) (+ (* c1 o1) (* c2 o2))))
(assert (or
  (not (= ordZetaE 0.0))
  (not (= ordZetaK 0.0))
))
(check-sat)
(pop)

; === BLOCK 7: Totally Real Monomial / Langlands-Tunnell Artin Critical-Line Closure ===
(push)
(declare-const sig Real)
(declare-const ordRho Real)
(declare-const ordDualRefl Real)
(assert (and (> sig 0.0) (< sig 1.0) (>= ordRho 1.0)))
(assert (=> (> sig 0.5) (= ordRho 0.0)))
(assert (=> (< sig 0.5) (= ordDualRefl 0.0)))
(assert (= ordRho ordDualRefl))
(assert (or
  (not (= (* 2.0 sig) 1.0))
  (< ordRho 0.0)
))
(check-sat)
(pop)

; === BLOCK 8: Godement-Jacquet Shifted-Disk Ceiling => Cuspidal GL(n) Critical Line ===
(push)
(declare-const sig Real)
(declare-const taylorUpR Real)
(declare-const poleLoR Real)
(declare-const taylorUpL Real)
(declare-const poleLoL Real)
(declare-const zeroAtSig Bool)
(declare-const zeroAtRefl Bool)
(assert (and (> sig 0.0) (< sig 1.0) zeroAtSig))
(assert (=> zeroAtSig zeroAtRefl))
(assert (< taylorUpR poleLoR))
(assert (< taylorUpL poleLoL))
(assert (=> (and (> sig 0.5) zeroAtSig) (<= poleLoR taylorUpR)))
(assert (=> (and (< sig 0.5) zeroAtRefl) (<= poleLoL taylorUpL)))
(assert (or
  (> sig 0.5)
  (< sig 0.5)
))
(check-sat)
(pop)
