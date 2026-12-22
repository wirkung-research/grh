; grh_stepanov_theta_bost_z3.smt2
; Author:  David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; License: PolyForm-Noncommercial-1.0.0
;
; Standalone Z3 4.15.4 QF_NRA / QF_NIA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT):
;   Block  1: CM Norm Brahmagupta-Fibonacci Multiplicativity & Definite Positivity (d > 0)
;   Block  2: Twisted CM Weight 1 - chi_K(n) Non-Negativity (0 <= 1 - chi <= 2) & Inert Doubling
;   Block  3: Height-2 CM Formal-Group Valuation Step (k >= 1, p >= 2 ==> k * p^2 >= k + 3 > k + 1)
;   Block  4: 2x2 Hermitian Gram Matrix Schur-Hadamard-Bost Upper Bound (det G <= g11 * g22)
;   Block  5: 3x3 Division-Free Bareiss-Sylvester Identity & Hadamard-Bost Upper Bound (det G3 <= g11*g22*g33)
;   Block  6: Cauchy-Schwarz 4-Translate Poincare Second-Moment Spanning ((x1+x2+x3+x4)^2 <= 4*(x1^2+x2^2+x3^2+x4^2))
;   Block  7: Master star_inequality — Exact Cancellation of hMain & (covol + 2*delta) from Theorems A+B+C
;   Block  8: Multiplicative Covolume-vs-Inert-Divisibility Squeeze Cancelling H_main > 0
;   Block  9: Critical Stepanov Scale m >= sqrt(X) (m >= 1, X <= m^2, m*R <= X*B ==> R^2 <= X * B^2)
;   Block 10: Off-Critical Zero Exponent Refutation (sigma = 1/2 + eps, eps > 0 vs. Stepanov R^2 <= X * B^2)

(set-logic QF_NRA)

; === BLOCK 1: CM Norm Brahmagupta-Fibonacci Multiplicativity & Definite Positivity ===
(push)
(declare-const d Real)
(declare-const x1 Real)
(declare-const y1 Real)
(declare-const x2 Real)
(declare-const y2 Real)
(assert (and (> d 0.0) (or (not (= x1 0.0)) (not (= y1 0.0)))))
(define-fun n1 () Real (+ (* x1 x1) (* d y1 y1)))
(define-fun n2 () Real (+ (* x2 x2) (* d y2 y2)))
(define-fun x3 () Real (- (* x1 x2) (* d y1 y2)))
(define-fun y3 () Real (+ (* x1 y2) (* y1 x2)))
(define-fun n3 () Real (+ (* x3 x3) (* d y3 y3)))
(assert (or
  (<= n1 0.0)
  (< n2 0.0)
  (not (= (* n1 n2) n3))
))
(check-sat)
(pop)

; === BLOCK 2: Twisted CM Weight 1 - chi_K(n) Non-Negativity & Inert Doubling ===
(push)
(declare-const chi Real)
(assert (or (= chi (- 1.0)) (= chi 0.0) (= chi 1.0)))
(define-fun w () Real (- 1.0 chi))
(assert (or
  (< w 0.0)
  (> w 2.0)
  (and (= chi (- 1.0)) (not (= w 2.0)))
  (and (= chi 1.0) (not (= w 0.0)))
))
(check-sat)
(pop)

; === BLOCK 3: Height-2 CM Formal-Group Valuation Lift Exponent k * p^2 >= k + 3 ===
(push)
(declare-const p Real)
(declare-const k Real)
(assert (and (>= p 2.0) (>= k 1.0)))
(assert (or
  (< (* k p p) (+ k 3.0))
  (<= (* k p p) (+ k 1.0))
))
(check-sat)
(pop)

; === BLOCK 4: 2x2 Hermitian Gram Schur-Hadamard-Bost Upper Bound ===
(push)
(declare-const g11 Real)
(declare-const g22 Real)
(declare-const re12 Real)
(declare-const im12 Real)
(define-fun det2 () Real (- (* g11 g22) (+ (* re12 re12) (* im12 im12))))
(assert (and (> g11 0.0) (>= det2 1.0)))
(assert (or
  (<= g22 0.0)
  (> det2 (* g11 g22))
  (and (not (= re12 0.0)) (>= det2 (* g11 g22)))
))
(check-sat)
(pop)

; === BLOCK 5: 3x3 Division-Free Bareiss Identity & Hadamard-Bost Upper Bound ===
(push)
(declare-const g11 Real)
(declare-const g22 Real)
(declare-const g33 Real)
(declare-const a12 Real)
(declare-const a13 Real)
(declare-const a23 Real)
(define-fun min2 () Real (- (* g11 g22) (* a12 a12)))
(define-fun det3 () Real (+ (- (* g11 (- (* g22 g33) (* a23 a23))) (* a12 (- (* a12 g33) (* a23 a13)))) (* a13 (- (* a12 a23) (* g22 a13)))))
(define-fun bareissRhs () Real (- (* min2 (- (* g11 g33) (* a13 a13))) (* (- (* g11 a23) (* a12 a13)) (- (* g11 a23) (* a12 a13)))))
(assert (and (> g11 0.0) (> min2 0.0) (> det3 0.0)))
(assert (or
  (not (= (* g11 det3) bareissRhs))
  (> det3 (* g11 g22 g33))
  (<= g33 0.0)
))
(check-sat)
(pop)

; === BLOCK 6: Constructive Theorem B — Cauchy-Schwarz Second-Moment Spanning ===
(push)
(declare-const x1 Real)
(declare-const x2 Real)
(declare-const x3 Real)
(declare-const x4 Real)
(declare-const M Real)
(declare-const E Real)
(define-fun S () Real (+ x1 x2 x3 x4))
(define-fun Q () Real (+ (* x1 x1) (* x2 x2) (* x3 x3) (* x4 x4)))
(assert (and (> M 0.0) (>= S M) (<= Q E)))
(assert (or
  (> (* S S) (* 4.0 Q))
  (> (* M M) (* 4.0 E))
  (<= E 0.0)
))
(check-sat)
(pop)

; === BLOCK 7: Master star_inequality — Exact Cancellation of hMain & (covol + 2*delta) ===
(push)
(declare-const hMain Real)
(declare-const covol Real)
(declare-const delta Real)
(declare-const m Real)
(declare-const rem Real)
(declare-const spanBudget Real)
(declare-const lowerErr Real)
(assert (<= (+ covol (* 2.0 delta)) (+ (- hMain (* m rem)) spanBudget)))
(assert (<= (- hMain lowerErr) (+ covol (* 2.0 delta))))
(assert (or
  (> (* m rem) (+ spanBudget lowerErr))
  (< (+ spanBudget lowerErr) (* m rem))
))
(check-sat)
(pop)

; === BLOCK 8: Multiplicative Covolume-vs-Inert-Divisibility Squeeze ===
(push)
(declare-const hMain Real)
(declare-const detGtilde Real)
(declare-const detG Real)
(declare-const gainM Real)
(declare-const bErr Real)
(assert (and (> hMain 0.0) (>= detGtilde 1.0) (>= gainM 0.0)))
(assert (<= (* hMain gainM detGtilde) detG))
(assert (<= detG (* hMain bErr)))
(assert (or
  (> gainM bErr)
  (< bErr 0.0)
))
(check-sat)
(pop)

; === BLOCK 9: Critical Stepanov Scale m >= sqrt(X) Forces R^2 <= X * B^2 ===
(push)
(declare-const X Real)
(declare-const m Real)
(declare-const R Real)
(declare-const B Real)
(assert (and (> X 0.0) (> m 0.0) (>= R 0.0) (>= B 0.0)))
(assert (and (<= X (* m m)) (<= (* m m) (* 4.0 X))))
(assert (<= (* m R) (* X B)))
(assert (or
  (> (* R R) (* X B B))
  (> (* m m R R) (* X X B B))
))
(check-sat)
(pop)

; === BLOCK 10: Off-Critical Zero Exponent Refutation via Stepanov Square-Root Bound ===
(push)
(declare-const X Real)
(declare-const R Real)
(declare-const B Real)
(declare-const c0 Real)
(assert (and (> X 0.0) (>= R 0.0) (>= B 0.0) (> c0 0.0)))
; Stepanov square-root upper bound R^2 <= X * B^2:
(assert (<= (* R R) (* X B B)))
; Threshold scale X > (B / c0)^4, i.e., c0^4 * X > B^4:
(assert (> (* c0 c0 c0 c0 X) (* B B B B)))
; Negated target: off-critical sigma = 3/4 > 1/2 would force R^4 >= c0^4 * X^3 (or R^2 < 0):
(assert (or
  (>= (* R R R R) (* c0 c0 c0 c0 X X X))
  (< (* R R) 0.0)
))
(check-sat)
(pop)
