{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryAction where

-- If a correction is controlled by one additive bit, differing
-- readings determine an actual commuting triangle in one direction.
-- No inverse to the correcting map is required.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

open IsGroupHom

apply : {Y : Pointed₀} → (Y →∙ Y) → Bool → (Y →∙ Y)
apply θ false = idfun∙ _
apply θ true = θ

module At {Y : Pointed₀} (θ : Y →∙ Y) (V : AbGroup ℓ-zero) (test : AbGroupHom V Scalars)
    (x y z : fst V) where
  private
    module A = AbGroupStr (snd V)
    module F = AbGroupStr (snd Scalars)

  act : Bool → Y →∙ Y
  act = apply θ
  f = act (fst test x)
  g = act (fst test y)
  Either = (x A.+ y ≡ A.0g) ⊎ (x A.+ y ≡ z)
  Result = ((x A.+ y ≡ A.0g) × (g ≡ idfun∙ Y ∘∙ f)) ⊎
    ((x A.+ y ≡ z) × ((g ≡ θ ∘∙ f) ⊎ (f ≡ θ ∘∙ g)))

  private
    opposite : (a b : Bool) → a F.+ b ≡ true →
      (act b ≡ θ ∘∙ act a) ⊎ (act a ≡ θ ∘∙ act b)
    opposite false false h = Empty.rec (true≢false (sym h))
    opposite false true h = inl (sym (∘∙-idˡ θ))
    opposite true false h = inr (sym (∘∙-idˡ θ))
    opposite true true h = Empty.rec (true≢false (sym h))

    equal : (a b : Bool) → a F.+ b ≡ false → a ≡ b
    equal false false h = refl
    equal false true h = Empty.rec (true≢false h)
    equal true false h = Empty.rec (true≢false h)
    equal true true h = refl

  abstract
    compare : fst test z ≡ true → Either → Result
    compare e (inl p) = inl (p , sym (cong act (equal (fst test x) (fst test y)
      (sym (pres· (snd test) x y) ∙ cong (fst test) p ∙ pres1 (snd test)))) ∙ sym (∘∙-idʳ f))
    compare e (inr p) = inr (p , opposite (fst test x) (fst test y)
      (sym (pres· (snd test) x y) ∙ cong (fst test) p ∙ e))
