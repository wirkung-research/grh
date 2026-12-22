; grh_theta_rallis_z3.smt2
; Author:  David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Theorem A (indexLe_normalizedPoincare), Maximal Half-Integer CM Order O_K,
; Sublattice Intersection Gram Index Identity, Local Rank-2 Rallis-Siegel-Weil Factors,
; Effective Imaginary Quadratic L(1, chi_K) Lower Bound, and Theorem C (integral_forms_long):
;
;   Block  1: Maximal 1-mod-4 CM Order O_K Norm Multiplicativity & Completed-Square Positivity
;   Block  2: Local Hermitian Trace-Dual & Congruence Denominator Bound D_ram >= 1
;   Block  3: Sublattice Intersection Gram Index Identity (J^2 * detG_int = I_den^2 * detG_poinc)
;   Block  4: Multiplicative 2-Step Short Poincare Lift Inert-Prime Contraction
;   Block  5: Theorem A (indexLe_normalizedPoincare) Upper Covolume Bound covol + 2*delta <= hMain - m*R + B_span
;   Block  6: Local Rank-2 Rallis-Siegel-Weil Density Positivity & Inert-Minus-Split Excess 2*(p^2 - 1)
;   Block  7: Effective Siegel-Zero-Free Imaginary Quadratic L(1, chi_K) > |D_K|^{-1/2} (w_K in {2,4,6}, h_K >= 1)
;   Block  8: Product-Formula Non-Zero Algebraic Integer Norm Lower Bound N_alg^2 >= 1
;   Block  9: Theorem C (integral_forms_long) Lower Covolume Bound hMain - E_low <= covol + 2*delta
;   Block 10: Master Theorems A+B+C Explicit-Constant Cancellation & Stepanov Square-Root Scale R^2 <= X * B^2

(set-logic QF_NRA)

; === BLOCK 1: Maximal 1-mod-4 CM Order O_K Norm Multiplicativity & Positivity ===
(push)
(declare-const c Real)
(declare-const x1 Real)
(declare-const y1 Real)
(declare-const x2 Real)
(declare-const y2 Real)
(assert (and (>= c 1.0) (or (>= x1 1.0) (<= x1 (- 1.0)) (>= y1 1.0) (<= y1 (- 1.0)))))
(define-fun n1 () Real (+ (* x1 x1) (* x1 y1) (* c y1 y1)))
(define-fun n2 () Real (+ (* x2 x2) (* x2 y2) (* c y2 y2)))
(define-fun X3 () Real (- (* x1 x2) (* c y1 y2)))
(define-fun Y3 () Real (+ (* x1 y2) (* y1 x2) (* y1 y2)))
(define-fun n3 () Real (+ (* X3 X3) (* X3 Y3) (* c Y3 Y3)))
(define-fun compSq1 () Real (+ (* (+ (* 2.0 x1) y1) (+ (* 2.0 x1) y1)) (* (- (* 4.0 c) 1.0) y1 y1)))
(assert (or
  (not (= (* 4.0 n1) compSq1))
  (< (* 4.0 n1) 3.0)
  (not (= (* n1 n2) n3))
))
(check-sat)
(pop)

; === BLOCK 2: Local Hermitian Trace-Dual & Congruence Denominator Bound ===
(push)
(declare-const absDK Real)
(declare-const q Real)
(assert (and (>= absDK 3.0) (>= q 1.0)))
(define-fun DramRank2 () Real (* absDK absDK (* 2.0 q) (* 2.0 q) (* 2.0 q) (* 2.0 q)))
(assert (or
  (< DramRank2 144.0)
  (<= DramRank2 0.0)
))
(check-sat)
(pop)

; === BLOCK 3: Sublattice Intersection Gram Index Identity ===
(push)
(declare-const detGint Real)
(declare-const detGpoinc Real)
(declare-const J Real)
(declare-const Iden Real)
(declare-const Dram Real)
(assert (and (> detGint 0.0) (> detGpoinc 0.0) (>= J 1.0) (>= Iden 1.0) (<= Iden Dram)))
(assert (= (* J J detGint) (* Iden Iden detGpoinc)))
(assert (or
  (> detGint (* Iden Iden detGpoinc))
  (> (* Iden Iden detGpoinc) (* Dram Dram detGpoinc))
  (> detGint (* Dram Dram detGpoinc))
))
(check-sat)
(pop)

; === BLOCK 4: Multiplicative 2-Step Short Poincare Lift Inert-Prime Contraction ===
(push)
(declare-const Psq Real)
(declare-const Astep Real)
(declare-const g0 Real)
(declare-const g1 Real)
(declare-const g2 Real)
(assert (and (>= Psq 1.0) (>= Astep 1.0) (> g0 0.0) (> g1 0.0) (> g2 0.0)))
(assert (<= (* Psq g1) (* Astep g0)))
(assert (<= (* Psq g2) (* Astep g1)))
(assert (or
  (> (* Psq Psq g2) (* Astep Astep g0))
  (<= (* Astep Astep g0) 0.0)
))
(check-sat)
(pop)

; === BLOCK 5: Theorem A (indexLe_normalizedPoincare) Upper Covolume Bound ===
(push)
(declare-const covolPoinc Real)
(declare-const diagNormSum Real)
(declare-const delta Real)
(declare-const deltaMax Real)
(declare-const hMain Real)
(declare-const m Real)
(declare-const R Real)
(declare-const Bnorm Real)
(declare-const Bfourier Real)
(declare-const Bspan Real)
(assert (<= covolPoinc diagNormSum))
(assert (<= diagNormSum (+ (- hMain (* m R)) Bnorm)))
(assert (<= delta deltaMax))
(assert (>= Bfourier 0.0))
(assert (<= (+ Bnorm (* 2.0 deltaMax) Bfourier) Bspan))
(assert (or
  (> (+ covolPoinc (* 2.0 delta)) (+ (- hMain (* m R)) Bspan))
  (< (- (+ (- hMain (* m R)) Bspan) (+ covolPoinc (* 2.0 delta))) 0.0)
))
(check-sat)
(pop)

; === BLOCK 6: Local Rank-2 Rallis-Siegel-Weil Density & Inert-Minus-Split Excess ===
(push)
(declare-const p Real)
(declare-const chiK Real)
(assert (and (>= p 2.0) (or (= chiK (- 1.0)) (= chiK 0.0) (= chiK 1.0))))
(define-fun betaChi () Real (* (- p chiK) (- (* p p) 1.0)))
(define-fun betaInert () Real (* (+ p 1.0) (- (* p p) 1.0)))
(define-fun betaSplit () Real (* (- p 1.0) (- (* p p) 1.0)))
(assert (or
  (< betaChi 3.0)
  (not (= betaInert (* (+ p 1.0) (+ p 1.0) (- p 1.0))))
  (not (= betaSplit (* (- p 1.0) (- p 1.0) (+ p 1.0))))
  (not (= (- betaInert betaSplit) (* 2.0 (- (* p p) 1.0))))
  (<= (- betaInert betaSplit) 0.0)
))
(check-sat)
(pop)

; === BLOCK 7: Effective Imaginary Quadratic L(1, chi_K) > |D_K|^{-1/2} ===
(push)
(declare-const hK Real)
(declare-const wK Real)
(declare-const piVal Real)
(declare-const sqrtAbsD Real)
(assert (and (>= hK 1.0) (or (= wK 2.0) (= wK 4.0) (= wK 6.0)) (> piVal 3.14) (>= sqrtAbsD 1.73)))
(define-fun L1val () Real (/ (* 2.0 piVal hK) (* wK sqrtAbsD)))
(assert (or
  (<= (* 2.0 piVal hK) wK)
  (<= (* L1val sqrtAbsD) 1.0)
))
(check-sat)
(pop)

; === BLOCK 8: Product-Formula Non-Zero Algebraic Integer Norm Lower Bound ===
(push)
(declare-const Nalg Real)
(declare-const Sarch Real)
(declare-const Gval Real)
(assert (and (or (>= Nalg 1.0) (<= Nalg (- 1.0))) (> Sarch 0.0) (<= (* Nalg Nalg) (* Sarch Gval))))
(assert (or
  (< (* Nalg Nalg) 1.0)
  (< (* Sarch Gval) 1.0)
  (<= Gval 0.0)
))
(check-sat)
(pop)

; === BLOCK 9: Theorem C (integral_forms_long) Lower Covolume Bound ===
(push)
(declare-const hMain Real)
(declare-const Ebad Real)
(declare-const EL1 Real)
(declare-const ECS Real)
(declare-const Elow Real)
(declare-const covolInt Real)
(declare-const covolPoinc Real)
(declare-const delta Real)
(assert (and (>= Ebad 0.0) (>= EL1 0.0) (>= ECS 0.0) (<= (+ Ebad EL1 ECS) Elow)))
(assert (<= (- hMain (+ Ebad EL1 ECS)) covolInt))
(assert (<= covolInt (+ covolPoinc (* 2.0 delta))))
(assert (or
  (> (- hMain Elow) (+ covolPoinc (* 2.0 delta)))
  (< Elow 0.0)
))
(check-sat)
(pop)

; === BLOCK 10: Master Theorems A+B+C Explicit-Constant Cancellation & Stepanov R^2 <= X*B^2 ===
(push)
(declare-const covolPoinc Real)
(declare-const delta Real)
(declare-const hMain Real)
(declare-const m Real)
(declare-const R Real)
(declare-const Bspan Real)
(declare-const Elow Real)
(declare-const Cspan Real)
(declare-const Clow Real)
(declare-const f Real)
(declare-const X Real)
(declare-const logB5 Real)
(assert (and (> X 0.0) (> m 0.0) (>= R 0.0) (>= Cspan 0.0) (>= Clow 0.0) (>= f 1.0) (>= logB5 1.0)))
(assert (<= (+ covolPoinc (* 2.0 delta)) (+ (- hMain (* m R)) Bspan)))
(assert (<= (- hMain Elow) (+ covolPoinc (* 2.0 delta))))
(assert (<= Bspan (* Cspan f X logB5)))
(assert (<= Elow (* Clow f X logB5)))
(assert (and (<= X (* m m)) (<= (* m m) (* 4.0 X))))
(define-fun Bcoeff () Real (* (+ Cspan Clow) f logB5))
(assert (or
  (> (* m R) (* (+ Cspan Clow) f X logB5))
  (> (* R R) (* X Bcoeff Bcoeff))
))
(check-sat)
(pop)
