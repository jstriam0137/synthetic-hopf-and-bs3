{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveDyadicExpansion where

-- Replace each genuine projective Cartan sum by its two possible
-- actions on each dyadic exponent. The square still has an exact
-- degree budget shared among all variables.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-zero; discreteℕ)
import Cubical.Data.Nat.Order as N
open import Cubical.Data.Bool using (Bool; false; true; _and_; _⊕_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (yes; no)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
open import HopfInvariantOne.Algebra.BinomialSymmetry using (choose₂-diagonal)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
import HopfInvariantOne.Algebra.ProjectiveDyadicCartanSum as Sum
open import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals using (total)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M
open M using (Monomial; single; append)

decode : ∀ {L} → Monomial L → Monomial L
decode (single l h) = single l (twoPower h)
decode (append m l h) = append (decode m) l (twoPower h)

choices : ℕ → ℕ → Bool → Bool → Bool
choices i p keep raise with i N.≟ p
... | N.lt q = keep
... | N.eq q = raise ⊕ keep
... | N.gt q = raise ⊕ keep

private
  collapse : ∀ i h (f : ℕ → Bool) keep raise → f 0 ≡ keep → f (twoPower h) ≡ raise →
    total i (λ j → choose₂ (twoPower h) j and f j) ≡ choices i (twoPower h) keep raise
  collapse i h f keep raise k r with i N.≟ twoPower h
  ... | N.lt q = Sum.At.below h f i q ∙ k
  ... | N.eq q = Sum.At.reached h f i (N.≤-reflexive (sym q)) ∙ cong₂ _⊕_ r k
  ... | N.gt q = Sum.At.reached h f i (N.<-weaken q) ∙ cong₂ _⊕_ r k

private
  point : ∀ {L} → ℕ → L → ℕ → (Monomial L → Bool) → Bool
  point zero l h f = f (single l h)
  point (suc i) l h f with discreteℕ (suc i) (twoPower h)
  ... | yes q = f (single l (suc h))
  ... | no q = false

sparse : ∀ {L} → ℕ → Monomial L → (Monomial L → Bool) → Bool
sparse i (single l h) f = point i l h f
sparse i (append m l h) f = choices i (twoPower h)
  (sparse i m (λ v → f (append v l h)))
  (sparse (i ∸ twoPower h) m (λ v → f (append v l (suc h))))

one : ∀ {L} i (m : Monomial L) (f : Monomial L → Bool) →
  M.step i (decode m) f ≡ sparse i m (λ v → f (decode v))
one zero (single l h) f = cong₂ _and_ (choose₂-zero-right p) (cong (λ j → f (single l j)) (+-zero p))
  where p = twoPower h
one (suc i) (single l h) f with discreteℕ (suc i) (twoPower h)
... | yes q = cong₂ _and_ (cong (choose₂ p) q ∙ choose₂-diagonal p) (cong (λ j → f (single l (p + j))) q)
  where p = twoPower h
... | no q = cong (_and f (single l (twoPower h + suc i))) (Sum.inactive h i q)
one i (append m l h) f = collapse i h (λ j → M.step (i ∸ j) (decode m) (λ u → f (append u l (twoPower h + j)))) _ _ keep raise
  where
  p = twoPower h
  keep : M.step (i ∸ 0) (decode m) (λ u → f (append u l (p + 0))) ≡ sparse i m (λ v → f (append (decode v) l p))
  keep = cong (λ x → M.step i (decode m) (λ v → f (append v l x))) (+-zero p) ∙ one i m (λ u → f (append u l p))
  raise = one (i ∸ p) m (λ u → f (append u l (p + p)))

expand : ∀ {L} → List ℕ → (Monomial L → Bool) → Monomial L → Bool
expand [] f = f
expand (i ∷ is) f m = sparse i m (expand is f)

module At (X L : Type₀) (axis : L → X → RP.X) where
  module A = M.At X L axis using (module Q; read; word-read; one-square)
  word : (ρ : A.Q.Coordinates) (is : List ℕ) (m : Monomial L) → A.read (A.word-read ρ is) (decode m) ≡ expand is (λ u → A.read ρ (decode u)) m
  word ρ [] m = refl
  word ρ (i ∷ is) m = A.one-square (A.word-read ρ is) i (decode m)
    ∙ one i m (A.read (A.word-read ρ is)) ∙ cong (sparse i m) (funExt (word ρ is))
