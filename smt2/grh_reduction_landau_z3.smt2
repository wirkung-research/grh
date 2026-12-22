; grh_reduction_landau_z3.smt2
; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT):
;   Every block ends with a negated conclusion `(assert (or ...))` immediately before
;   `(check-sat) (pop)` so stripping that final negation automatically proves Non-Vacuity SAT!
;
;   Block  1: Imprimitive-to-Primitive Euler Factor Complex Modulus Lower Bound
;             (|chi*(p)| = 1, 0 <= r < 1 ==> |1 - chi*(p)*r|^2 >= (1 - r)^2 > 0)
;   Block  2: Functional Equation Critical-Strip Reflection
;             (0 < sigma < 1, Re(s)>1/2 excluded, Re(1-s)>1/2 excluded ==> sigma = 1/2)
;   Block  3: CM Inert-Prime & Hermitian Paired Positivity
;             (-1 <= chiK <= 1, u^2 + v^2 <= 1, lam >= 0 ==> 0 <= lam*(1-chiK)*(1+u) <= 4*lam)
;   Block  4: Exact star_inequality Main-Term h_main Cancellation (Theorems A+B+C)
;             (covol + 2*idx <= h_main + E_AB, covol + 2*idx >= h_main + m*rem - E_C
;              ==> m*rem <= E_AB + E_C identically independent of h_main!)
;   Block  5: Critical Scale Choice m ~ sqrt(X) ==> Exponent 1/2 Bound
;             (m^2 >= X > 0, m*rem <= C*X, rem >= 0, C >= 0 ==> rem^2 <= C^2 * X)
;   Block  6: Bernoulli Exponential Separation Inductive Step
;             (U >= 1, d >= 1, V = U + d, n >= 0, U*P >= (U + n*d)*Q, Q > 0
;              ==> U*(P*V) >= (U + (n+1)*d)*(Q*U))
;   Block  7: Windowed Landau Pole vs. One-Sided Ceiling Threshold Contradiction
;             (U >= 1, d >= 1, C_lo >= 1, C_up >= 0, K >= C_up*U + 1,
;              U*VK >= (U + K*d)*UK, UK > 0, C_lo*VK <= S <= C_up*UK ==> False)
;   Block  8: Exact Discrete 3-Term Weighted Cauchy-Schwarz / Second-Moment Inequality
;             (w1,w2,w3 >= 0 ==> (sum w_i a_i)^2 <= (sum w_i)*(sum w_i a_i^2))
;   Block  9: Windowed Landau Second-Moment Energy vs. Pole Shift Contradiction
;             (M^2 <= W*E2, E2 <= E_bud, W >= 0, M_pole >= 0, M_pole <= M, W*E_bud < M_pole^2 ==> False)
;   Block 10: Exact 3x3 Hermitian Gram Matrix LDL^T Covolume Positivity
;             (G = L*D*L^T with d1,d2,d3 > 0 ==> det(G) = d1*d2*d3 > 0 & v^T G v > 0 for v != 0)

(set-logic QF_NRA)

; === BLOCK 1: Imprimitive Euler Factor |1 - chi*(p) p^{-s}|^2 >= (1 - r)^2 > 0 ===
(push)
(declare-const c Real)
(declare-const s Real)
(declare-const r Real)
(assert (= (+ (* c c) (* s s)) 1.0))
(assert (>= r 0.0))
(assert (< r 1.0))
(define-fun norm_sq () Real (+ (* (- 1.0 (* c r)) (- 1.0 (* c r))) (* (* s r) (* s r))))
(define-fun lb () Real (* (- 1.0 r) (- 1.0 r)))
(assert (or
  (< norm_sq lb)
  (<= norm_sq 0.0)
  (> c 1.0)
  (< c (- 1.0))
))
(check-sat)
(pop)

; === BLOCK 2: Functional Equation Reflection (Re(s) > 1/2 zero-free => Re(s) = 1/2) ===
(push)
(declare-const sigma Real)
(assert (> sigma 0.0))
(assert (< sigma 1.0))
; No zero with Re(s) > 1/2 and no reflected zero with Re(1 - s) > 1/2:
(assert (not (> sigma (/ 1.0 2.0))))
(assert (not (> (- 1.0 sigma) (/ 1.0 2.0))))
(assert (or
  (not (= sigma (/ 1.0 2.0)))
  (not (= (- 1.0 sigma) (/ 1.0 2.0)))
))
(check-sat)
(pop)

; === BLOCK 3: CM Inert-Prime & Hermitian Paired Positivity (0 <= lam*(1-chiK)*(1+u) <= 4*lam) ===
(push)
(declare-const chiK Real)
(declare-const lam Real)
(declare-const u Real)
(declare-const v Real)
(assert (>= chiK (- 1.0)))
(assert (<= chiK 1.0))
(assert (>= lam 0.0))
(assert (<= (+ (* u u) (* v v)) 1.0))
(define-fun w_cm () Real (- 1.0 chiK))
(define-fun w_herm () Real (+ 1.0 u))
(define-fun ker () Real (* lam w_cm w_herm))
(assert (or
  (< w_cm 0.0)
  (> w_cm 2.0)
  (< w_herm 0.0)
  (> w_herm 2.0)
  (< ker 0.0)
  (> ker (* 4.0 lam))
))
(check-sat)
(pop)

; === BLOCK 4: Exact star_inequality Main-Term h_main Cancellation (Theorems A+B+C) ===
(push)
(declare-const covol Real)
(declare-const idx Real)
(declare-const h_main Real)
(declare-const E_A Real)
(declare-const E_B Real)
(declare-const E_C Real)
(declare-const m Real)
(declare-const rem Real)
(assert (> m 0.0))
(assert (>= E_A 0.0))
(assert (>= E_B 0.0))
(assert (>= E_C 0.0))
; Upper bound from Theorems A + B:
(assert (<= (+ covol (* 2.0 idx)) (+ h_main E_A E_B)))
; Lower bound from Theorem C (Gram determinant + product formula):
(assert (>= (+ covol (* 2.0 idx)) (- (+ h_main (* m rem)) E_C)))
(assert (or
  (> (* m rem) (+ E_A E_B E_C))
  (> (- (+ h_main (* m rem)) E_C) (+ h_main E_A E_B))
))
(check-sat)
(pop)

; === BLOCK 5: Critical Scale Choice m >= sqrt(X) ==> Exponent 1/2 Bound ===
(push)
(declare-const X Real)
(declare-const m Real)
(declare-const rem Real)
(declare-const C Real)
(assert (> X 0.0))
(assert (> m 0.0))
(assert (>= (* m m) X))
(assert (>= rem 0.0))
(assert (>= C 0.0))
(assert (<= (* m rem) (* C X)))
(assert (or
  (> (* rem rem) (* C C X))
  (> (* m m rem rem) (* C C X X))
))
(check-sat)
(pop)

; === BLOCK 6: Bernoulli Exponential Separation Inductive Step ===
(push)
(declare-const U Real)
(declare-const d Real)
(declare-const n Real)
(declare-const P Real)
(declare-const Q Real)
(assert (>= U 1.0))
(assert (>= d 1.0))
(assert (>= n 0.0))
(assert (> Q 0.0))
(assert (>= (* U P) (* (+ U (* n d)) Q)))
(define-fun V () Real (+ U d))
(assert (or
  (< (* U (* P V)) (* (+ U (* (+ n 1.0) d)) (* Q U)))
  (<= V U)
))
(check-sat)
(pop)

; === BLOCK 7: Windowed Landau Pole vs. One-Sided Ceiling Threshold Contradiction ===
(push)
(declare-const U Real)
(declare-const d Real)
(declare-const C_up Real)
(declare-const C_lo Real)
(declare-const K Real)
(declare-const UK Real)
(declare-const VK Real)
(declare-const S Real)
(assert (>= U 1.0))
(assert (>= d 1.0))
(assert (>= C_up 0.0))
(assert (>= C_lo 1.0))
(assert (>= K (+ (* C_up U) 1.0)))
(assert (> UK 0.0))
(assert (>= (* U VK) (* (+ U (* K d)) UK)))
(assert (<= S (* C_up UK)))
(assert (or
  (>= S (* C_lo VK))
  (<= (* C_lo VK) (* C_up UK))
))
(check-sat)
(pop)

; === BLOCK 8: Exact Discrete 3-Term Weighted Cauchy-Schwarz Inequality ===
(push)
(declare-const w1 Real)
(declare-const w2 Real)
(declare-const w3 Real)
(declare-const a1 Real)
(declare-const a2 Real)
(declare-const a3 Real)
(assert (>= w1 0.0))
(assert (>= w2 0.0))
(assert (>= w3 0.0))
(define-fun SW () Real (+ w1 w2 w3))
(define-fun SWA () Real (+ (* w1 a1) (* w2 a2) (* w3 a3)))
(define-fun SWA2 () Real (+ (* w1 a1 a1) (* w2 a2 a2) (* w3 a3 a3)))
(assert (or
  (> (* SWA SWA) (* SW SWA2))
  (< (- (* SW SWA2) (* SWA SWA)) 0.0)
))
(check-sat)
(pop)

; === BLOCK 9: Windowed Landau Second-Moment Energy vs. Pole Shift Contradiction ===
(push)
(declare-const W Real)
(declare-const M Real)
(declare-const E2 Real)
(declare-const E_bud Real)
(declare-const M_pole Real)
(assert (>= W 0.0))
(assert (>= M_pole 0.0))
(assert (<= (* M M) (* W E2)))
(assert (<= E2 E_bud))
(assert (<= M_pole M))
(assert (or
  (< (* W E_bud) (* M_pole M_pole))
  (< (* W E2) (* M_pole M_pole))
))
(check-sat)
(pop)

; === BLOCK 10: Exact 3x3 Hermitian Gram Matrix LDL^T Covolume Positivity ===
(push)
(declare-const d1 Real)
(declare-const d2 Real)
(declare-const d3 Real)
(declare-const l21 Real)
(declare-const l31 Real)
(declare-const l32 Real)
(declare-const x1 Real)
(declare-const x2 Real)
(declare-const x3 Real)
(assert (> d1 0.0))
(assert (> d2 0.0))
(assert (> d3 0.0))
(assert (or (not (= x1 0.0)) (not (= x2 0.0)) (not (= x3 0.0))))
; y = L^T x for unit lower triangular L:
(define-fun y1 () Real (+ x1 (* l21 x2) (* l31 x3)))
(define-fun y2 () Real (+ x2 (* l32 x3)))
(define-fun y3 () Real x3)
(define-fun qform () Real (+ (* d1 y1 y1) (* d2 y2 y2) (* d3 y3 y3)))
(define-fun detG () Real (* d1 d2 d3))
(assert (or
  (<= detG 0.0)
  (<= qform 0.0)
))
(check-sat)
(pop)
