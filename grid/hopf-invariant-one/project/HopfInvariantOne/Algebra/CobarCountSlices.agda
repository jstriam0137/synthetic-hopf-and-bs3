{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CobarCountSlices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (Bool; true; false; Bool→Type; isSetBool)
open import Cubical.Data.Sigma
import Cubical.Data.Vec.Base as V
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorWordCounts as C
import HopfInvariantOne.Algebra.DirectSumSubsetBasis as Subset
import HopfInvariantOne.Algebra.AugmentedTensorContraction as Coefficients
open import HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights using (dot)

private
  to-true : (b : Bool) → Bool→Type b → b ≡ true
  to-true true _ = refl
  zeroes : (n : ℕ) → E.Index n
  zeroes zero = tt
  zeroes (suc n) = 0 , zeroes n
  size-zero : (n : ℕ) → E.degree n (zeroes n) ≡ 0
  size-zero zero = refl
  size-zero (suc n) = size-zero n
  zero-weight : ∀ {n} (ks : V.Vec ℕ n) → dot ks (zeroes n) ≡ 0
  zero-weight V.[] = refl
  zero-weight (_ V.∷ ks) = zero-weight ks
  only-empty : ∀ n (a : E.Index n) → E.degree n a ≡ 0 → zeroes n ≡ a
  only-empty zero tt p = refl
  only-empty (suc n) (h , a) p = cong₂ _,_ (sym (m+n≡0→m≡0×n≡0 p .fst))
    (only-empty n a (m+n≡0→m≡0×n≡0 p .snd))

module At (n : ℕ) (ks : V.Vec ℕ n) where
  Slice : ℕ → ℕ → Type₀
  Slice r t = Σ[ a ∈ C.Construction.Index n r ] dot ks (a .fst) ≡ t

  -- The actual index of the positive cobar cohomology direct-sum
  -- basis, selected with boolean equality at the given internal weight.
  module Selected (q t : ℕ) = Subset.Construction (C.Construction.Index n (suc q))
    Coefficients.Scalars (λ a → dot ks (a .fst) ≡ᵇ t) using (Index)
  positive : ∀ q t → Iso (Selected.Index q t) (Slice (suc q) t)
  Iso.fun (positive q t) (a , selected) = a , ≡ᵇ→≡ (subst Bool→Type (sym selected) tt)
  Iso.inv (positive q t) (a , wt) = a , to-true _ (≡→≡ᵇ wt)
  Iso.sec (positive q t) z = Σ≡Prop (λ _ → isSetℕ _ _) refl
  Iso.ret (positive q t) z = Σ≡Prop (λ _ → isSetBool _ _) refl

  -- The empty count vector contributes one scalar in (0,0).
  zero-slice : ∀ t → Iso (Slice 0 t) (0 ≡ t)
  Iso.fun (zero-slice t) ((a , p) , w) = sym (zero-weight ks) ∙ cong (dot ks) (only-empty n a p) ∙ w
  Iso.inv (zero-slice t) e = (zeroes n , size-zero n) , zero-weight ks ∙ e
  Iso.sec (zero-slice t) e = isSetℕ _ _ _ _
  Iso.ret (zero-slice t) ((a , p) , w) = Σ≡Prop (λ _ → isSetℕ _ _)
    (Σ≡Prop (λ _ → isSetℕ _ _) (only-empty n a p))
