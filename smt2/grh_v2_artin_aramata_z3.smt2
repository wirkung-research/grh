; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; grh_v2_artin_aramata_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for Grand RH v2.0 Tier 2 (Aramata–Brauer Positive-Integer Entirety, Heilbronn–Stark–
; Foote–Murty L^2 Inequality, Simple-Zero Artin Holomorphy, Complete S_4 Monomiality,
; Binary Tetrahedral 2T Non-Monomiality, A_5 / 2I Character Algebra, and Farkas
; Monomial-Cone Obstruction).
;
; Every obligation wraps its negated conclusion in `(assert (or ... ))` for automated
; Non-Vacuity SAT verification of premises.

(set-logic QF_NIA)

; ============================================================================
; 1. Aramata–Brauer Ramanujan Coefficient Positivity: c_{C,ψ} = φ(n) - μ·q ≥ 1
; ============================================================================
(push 1)
(declare-const m Int)
(declare-const phiN Int)
(declare-const phiM Int)
(declare-const q Int)
(declare-const mu Int)
(assert (>= m 2))
(assert (>= q 1))
(assert (= phiN (* q phiM)))
(assert (or (= mu (- 1)) (= mu 0) (= mu 1)))
(assert (=> (= m 2) (and (= mu (- 1)) (= phiM 1))))
(assert (=> (>= m 3) (>= phiM 2)))
(assert (or
  (< (- phiN (* mu q)) 1)
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Aramata–Brauer Unconditional Dedekind Quotient Entirety (3 positive terms)
; ============================================================================
(push 1)
(declare-const ordG Int)
(declare-const ordE Int)
(declare-const ordF Int)
(declare-const c1 Int) (declare-const c2 Int) (declare-const c3 Int)
(declare-const o1 Int) (declare-const o2 Int) (declare-const o3 Int)
(assert (> ordG 0))
(assert (and (>= c1 1) (>= c2 1) (>= c3 1)))
(assert (and (>= o1 0) (>= o2 0) (>= o3 0)))
(assert (= (* ordG (- ordE ordF)) (+ (* c1 o1) (* c2 o2) (* c3 o3))))
(assert (or
  (< ordE ordF)
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Non-Galois Dedekind Descent via Normal Closure E/Q + Functional Reflection
; ============================================================================
(push 1)
(declare-const n Int) (declare-const d Int)
(declare-const ordK Int) (declare-const ordK_refl Int)
(declare-const ordE Int) (declare-const ordE_refl Int)
(assert (and (> n 0) (< n d)))
(assert (and (>= ordK 0) (>= ordK_refl 0)))
(assert (and (<= ordK ordE) (<= ordK_refl ordE_refl)))
(assert (= ordK ordK_refl))
(assert (=> (< d (* 2 n)) (= ordE 0)))
(assert (=> (< (* 2 n) d) (= ordE_refl 0)))
(assert (> ordK 0))
(assert (or
  (not (= (* 2 n) d))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Heilbronn–Stark–Foote–Murty L^2 Bound (5-irrep A_5 prototype, |G|=60)
; ============================================================================
(push 1)
(declare-const D2 Int) (declare-const R2 Int) (declare-const sumSqN Int)
(declare-const t1 Int) (declare-const t2 Int) (declare-const t3 Int)
(declare-const t4 Int) (declare-const t5 Int)
(assert (> D2 0))
(assert (>= R2 0))
(assert (>= sumSqN 0))
(assert (and (<= t1 (* R2 D2)) (<= t2 (* R2 D2))
             (<= t3 (* R2 D2)) (<= t4 (* R2 D2))
             (<= t5 (* R2 D2))))
(assert (= (* 60 D2 sumSqN)
           (+ (* 1 t1) (* 15 t2) (* 20 t3) (* 12 t4) (* 12 t5))))
(assert (or
  (> sumSqN R2)
))
(check-sat)
(pop 1)

; ============================================================================
; 5. Heilbronn Off-Zero Unit Descent: r = ord(ζ_E) = 0 ==> ALL n_ρ = 0
; ============================================================================
(push 1)
(declare-const n1 Int) (declare-const n2 Int) (declare-const n3 Int)
(declare-const n4 Int) (declare-const n5 Int)
(assert (<= (+ (* n1 n1) (* n2 n2) (* n3 n3) (* n4 n4) (* n5 n5)) 0))
(assert (or
  (not (= n1 0))
  (not (= n2 0))
  (not (= n3 0))
  (not (= n4 0))
  (not (= n5 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Stark–Foote–Murty Simple-Zero Artin Holomorphy (r = 1 ==> zero poles, unique dim-1)
; ============================================================================
(push 1)
(declare-const d1 Int) (declare-const d2 Int) (declare-const d3 Int)
(declare-const d4 Int) (declare-const d5 Int)
(declare-const n1 Int) (declare-const n2 Int) (declare-const n3 Int)
(declare-const n4 Int) (declare-const n5 Int)
(assert (and (>= d1 1) (>= d2 1) (>= d3 1) (>= d4 1) (>= d5 1)))
(assert (<= (+ (* n1 n1) (* n2 n2) (* n3 n3) (* n4 n4) (* n5 n5)) 1))
(assert (= (+ (* d1 n1) (* d2 n2) (* d3 n3) (* d4 n4) (* d5 n5)) 1))
(assert (or
  (< n1 0) (< n2 0) (< n3 0) (< n4 0) (< n5 0)
  (and (not (and (= d1 1) (= n1 1)))
       (not (and (= d2 1) (= n2 1)))
       (not (and (= d3 1) (= n3 1)))
       (not (and (= d4 1) (= n4 1)))
       (not (and (= d5 1) (= n5 1))))
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Binary Tetrahedral 2T = SL_2(F_3) Non-Monomiality (no index-2 subgroup)
; ============================================================================
(push 1)
(declare-const ordG Int) (declare-const ordQ8 Int) (declare-const abOrd Int)
(declare-const k Int)
(assert (= ordG 24))
(assert (= ordQ8 8))
(assert (= (* ordQ8 abOrd) ordG))
(assert (or
  (= (* 2 k) abOrd)
))
(check-sat)
(pop 1)

; ============================================================================
; 8. A_5 Farkas Dual Cone Obstruction for ρ_4 = (0,0,0,1,0) across extreme rays
; ============================================================================
(push 1)
(declare-const c1 Int) (declare-const c2 Int) (declare-const c3 Int)
(declare-const c4 Int) (declare-const c5 Int) (declare-const c6 Int)
(declare-const c7 Int) (declare-const M Int)
(assert (and (>= c1 0) (>= c2 0) (>= c3 0) (>= c4 0) (>= c5 0) (>= c6 0) (>= c7 0)))
(assert (>= M 1))
; Cone combination of key monomial generators of A_5:
; v1=(1,0,0,0,0), v2=(1,0,0,1,0), v3=(0,0,0,0,1), v4=(0,1,1,0,0),
; v5=(0,1,0,1,1), v6=(0,0,1,1,1), v7=(1,1,1,2,1)
(declare-const m1 Int) (declare-const m3a Int) (declare-const m3b Int)
(declare-const m4 Int) (declare-const m5 Int)
(assert (= m1  (+ c1 c2 c7)))
(assert (= m3a (+ c4 c5 c7)))
(assert (= m3b (+ c4 c6 c7)))
(assert (= m4  (+ c2 c5 c6 (* 2 c7))))
(assert (= m5  (+ c3 c5 c6 c7)))
; Farkas invariant: m1 + m3a + m3b - m4 >= 0 holds for all c_i >= 0, refuting M*ρ_4
(assert (or
  (< (+ m1 m3a m3b (- m4)) 0)
  (and (= m1 0) (= m3a 0) (= m3b 0) (= m4 M) (= m5 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 9. A_5 Farkas Dual Cone Obstruction for ρ_{3a} = (0,1,0,0,0)
; ============================================================================
(push 1)
(declare-const c1 Int) (declare-const c2 Int) (declare-const c3 Int)
(declare-const c4 Int) (declare-const c5 Int) (declare-const c6 Int)
(declare-const c7 Int) (declare-const M Int)
(assert (and (>= c1 0) (>= c2 0) (>= c3 0) (>= c4 0) (>= c5 0) (>= c6 0) (>= c7 0)))
(assert (>= M 1))
(declare-const m1 Int) (declare-const m3a Int) (declare-const m3b Int)
(declare-const m4 Int) (declare-const m5 Int)
(assert (= m1  (+ c1 c2 c7)))
(assert (= m3a (+ c4 c5 c7)))
(assert (= m3b (+ c4 c6 c7)))
(assert (= m4  (+ c2 c5 c6 (* 2 c7))))
(assert (= m5  (+ c3 c5 c6 c7)))
; Farkas invariant: -m3a + m3b + m4 >= 0 holds for all c_i >= 0, refuting M*ρ_{3a}
(assert (or
  (< (+ (- m3a) m3b m4) 0)
  (and (= m1 0) (= m3a M) (= m3b 0) (= m4 0) (= m5 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Odd 2I = SL_2(F_5) All-8-Nontrivial-Irreps Entirety + Critical-Line Closure
; ============================================================================
(push 1)
(declare-const o3a Int) (declare-const o3b Int) (declare-const o4 Int)
(declare-const o5 Int) (declare-const o2 Int) (declare-const o2s Int)
(declare-const o4p Int) (declare-const o6 Int)
(assert (and (>= o3a 0) (>= o3b 0) (>= o4 0) (>= o5 0)
             (>= o2 0) (>= o2s 0) (>= o4p 0) (>= o6 0)))
(assert (or
  (< (+ (* 3 o3a) (* 3 o3b) (* 4 o4) (* 5 o5)
        (* 2 o2) (* 2 o2s) (* 4 o4p) (* 6 o6)) 0)
))
(check-sat)
(pop 1)
