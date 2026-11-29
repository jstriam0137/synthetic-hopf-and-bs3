{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridEnergy where

-- Natural-number norm estimates for the actual integral algebras.
-- The proofs recurse on coordinates, not on a list of product cells.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat as N
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
import Cubical.Data.Int as Z
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Hopf.Spheres.Index using
  (AlgebraCase; real; complex; quaternionic; octonionic; coordinate-dimension)
import Hopf.Algebra.FiniteAlgebra as Algebra

square : ℕ → ℕ
square n = n N.· n

energy : {n : ℕ} → (F.Fin n → ℤ) → ℕ
energy {zero} v = 0
energy {suc n} v = square (abs (v F.zero)) N.+ energy (λ i → v (F.suc i))

square-positive : (z : ℤ) → pos (square (abs z)) ≡ z Z.· z
square-positive (pos n) = Z.pos·pos n n
square-positive (negsuc n) = Z.pos·pos (suc n) (suc n) ∙ sym (Z.negsuc·negsuc n n)

private
  accumulate-nat : (n : ℕ) → ℕ → (F.Fin n → ℤ) → ℕ
  accumulate-nat zero acc v = acc
  accumulate-nat (suc n) acc v =
    accumulate-nat n (acc N.+ square (abs (v F.zero))) (λ i → v (F.suc i))

  accumulate-int : (n : ℕ) → ℤ → (F.Fin n → ℤ) → ℤ
  accumulate-int zero acc v = acc
  accumulate-int (suc n) acc v =
    accumulate-int n (acc Z.+ (v F.zero Z.· v F.zero)) (λ i → v (F.suc i))

  accumulate-right : (n acc : ℕ) (v : F.Fin n → ℤ) →
    accumulate-nat n acc v ≡ acc N.+ energy v
  accumulate-right zero acc v = sym (N.+-zero acc)
  accumulate-right (suc n) acc v =
    accumulate-right n (acc N.+ square (abs (v F.zero))) (λ i → v (F.suc i)) ∙
    sym (N.+-assoc acc (square (abs (v F.zero))) (energy (λ i → v (F.suc i))))

  accumulate-positive : (n acc : ℕ) (v : F.Fin n → ℤ) →
    pos (accumulate-nat n acc v) ≡ accumulate-int n (pos acc) v
  accumulate-positive zero acc v = refl
  accumulate-positive (suc n) acc v =
    accumulate-positive n (acc N.+ square (abs (v F.zero))) (λ i → v (F.suc i)) ∙
    cong (λ z → accumulate-int n z (λ i → v (F.suc i)))
      (Z.pos+ acc (square (abs (v F.zero))) ∙ cong (Z._+_ (pos acc)) (square-positive (v F.zero)))

  integer-fold : {n : ℕ} → (F.Fin n → ℤ) → ℤ
  integer-fold {zero} v = pos 0
  integer-fold {suc n} v =
    accumulate-int n (v F.zero Z.· v F.zero) (λ i → v (F.suc i))

  energy-positive : {n : ℕ} (v : F.Fin n → ℤ) → pos (energy v) ≡ integer-fold v
  energy-positive {zero} v = refl
  energy-positive {suc n} v =
    cong pos (sym (accumulate-right n (square (abs (v F.zero))) (λ i → v (F.suc i)))) ∙
    accumulate-positive n (square (abs (v F.zero))) (λ i → v (F.suc i)) ∙
    cong (λ z → accumulate-int n z (λ i → v (F.suc i))) (square-positive (v F.zero))

  fold-is-algebra-norm : (a : AlgebraCase) (v : Algebra.Integer.Coordinates a) →
    integer-fold v ≡ Algebra.Integer.vector-norm a v
  fold-is-algebra-norm real v = refl
  fold-is-algebra-norm complex v = refl
  fold-is-algebra-norm quaternionic v = refl
  fold-is-algebra-norm octonionic v = refl

energy-is-integer-norm : (a : AlgebraCase) (v : Algebra.Integer.Coordinates a) →
  pos (energy v) ≡ Algebra.Integer.vector-norm a v
energy-is-integer-norm a v = energy-positive v ∙ fold-is-algebra-norm a v

energy-multiplicative : (a : AlgebraCase) (x y : Algebra.Integer.Coordinates a) →
  energy (Algebra.Integer.vector-product a x y) ≡ energy x N.· energy y
energy-multiplicative a x y = Z.injPos
  (energy-is-integer-norm a (Algebra.Integer.vector-product a x y) ∙
    Algebra.Integer.vector-norm-multiplicative a x y ∙
    cong₂ Z._·_ (sym (energy-is-integer-norm a x)) (sym (energy-is-integer-norm a y)) ∙
    sym (Z.pos·pos (energy x) (energy y)))

mul-left-monotone : {a b c : ℕ} → a O.≤ b → c N.· a O.≤ c N.· b
mul-left-monotone {a} {b} {c} h =
  subst2 O._≤_ (N.·-comm a c) (N.·-comm b c) (O.≤-·ʳ {k = c} h)

mul-monotone : {a b c d : ℕ} → a O.≤ b → c O.≤ d → a N.· c O.≤ b N.· d
mul-monotone {a} {b} {c} {d} h k = O.≤-trans (O.≤-·ʳ {k = c} h) (mul-left-monotone {c = b} k)

square-monotone : {a b : ℕ} → a O.≤ b → square a O.≤ square b
square-monotone h = mul-monotone h h

coordinate-energy-bound : {n : ℕ} (v : F.Fin n → ℤ) (i : F.Fin n) →
  square (abs (v i)) O.≤ energy v
coordinate-energy-bound {suc n} v F.zero = O.≤SumLeft
coordinate-energy-bound {suc n} v (F.suc i) =
  O.≤-trans (coordinate-energy-bound (λ j → v (F.suc j)) i) O.≤SumRight

energy-upper-bound : {n : ℕ} (v : F.Fin n → ℤ) (threshold : ℕ) →
  ((i : F.Fin n) → abs (v i) O.≤ threshold) → energy v O.≤ n N.· square threshold
energy-upper-bound {zero} v threshold h = O.≤-refl
energy-upper-bound {suc n} v threshold h =
  O.≤-+-≤ (square-monotone (h F.zero))
    (energy-upper-bound (λ i → v (F.suc i)) threshold (λ i → h (F.suc i)))

private
  strict-from-not-below : {m n : ℕ} → ¬ (n O.≤ m) → m O.< n
  strict-from-not-below {m} {n} h with O.splitℕ-< m n
  ... | inl p = p
  ... | inr p = Empty.rec (h p)

large-coordinate : {n : ℕ} (v : F.Fin n → ℤ) (threshold : ℕ) →
  n N.· square threshold O.< energy v →
  Σ[ i ∈ F.Fin n ] threshold O.< abs (v i)
large-coordinate v threshold gap with F.∀Dec (λ i → abs (v i) O.≤ threshold)
  (λ i → O.≤Dec (abs (v i)) threshold)
... | inl h = Empty.rec (O.<-asym gap (energy-upper-bound v threshold h))
... | inr (i , h) = i , strict-from-not-below h

-- This gives an actual axis witness, using only finitely many coordinate
-- comparisons.  Bounds for every vertex of a boundary cell and a product
-- perturbation estimate are still separate geometric obligations.
product-margin : (a : AlgebraCase) (radius threshold : ℕ)
  (x y : Algebra.Integer.Coordinates a) →
  square radius O.≤ energy x → square radius O.≤ energy y →
  coordinate-dimension a N.· square threshold O.< square radius N.· square radius →
  Σ[ i ∈ F.Fin (coordinate-dimension a) ]
    threshold O.< abs (Algebra.Integer.vector-product a x y i)
product-margin a radius threshold x y rx ry gap =
  large-coordinate (Algebra.Integer.vector-product a x y) threshold
    (O.<≤-trans gap (subst (λ e → square radius N.· square radius O.≤ e)
      (sym (energy-multiplicative a x y)) (mul-monotone rx ry)))
