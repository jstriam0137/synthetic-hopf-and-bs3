{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.StrictSmashMappingChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (post∘∙equiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; _⋀∙→refl_; ⋀-fun≡)
import HopfInvariantOne.Geometry.SmashFactorNaturality as Core
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashTotalConeData as Total
import HopfInvariantOne.Serre.StrictSmashSquare as Strict
import HopfInvariantOne.Continuation.SmashSeamMapping as Seam
import HopfInvariantOne.Continuation.CartesianSmashLatching as Cart

fast : ∀ {ℓ} {A C : Pointed ℓ} {B D : Type ℓ} (f : typ A → B) (g : typ C → D) →
  (_⋀→∙_ {A = A} {B = C} (f , refl) (g , refl)) ≡ (f ⋀∙→refl g)
fast f g = ΣPathP ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
  (λ a → flipSquare (sym (rUnit (push (inl (f a)))))) (λ c → flipSquare (sym (rUnit (push (inr (g c)))))))) , refl)

module At {ℓ : Level} {A C : Pointed ℓ} {B D : Type ℓ} (f : typ A → B) (g : typ C → D) where
  module N = Total.Smash {A = A} {C = C} (f , refl) (g , refl)
  module K = Strict.Construction {A = A} {B = C} f g
  module R = Cart.At {A = A} {C = C} f g
  private
    module S = Total.SquareData K.vertical-before K.horizontal-before K.horizontal-after K.vertical-after K.pointed-square
    α = fast {A = A} {C = C} (λ a → a) g
    β = fast {A = A} {C = C} f (λ z → z)
    h = fast {A = A} {C = D , g (pt C)} f (λ d → d)
    v = fast {A = B , f (pt A)} {C = C} (λ b → b) g
    M = (A ⋀∙ C) →∙ ((B , f (pt A)) ⋀∙ (D , g (pt C)))
    lhs : (i : I) → M
    lhs = λ i → h i ∘∙ α i
    rhs : (i : I) → M
    rhs = λ i → v i ∘∙ β i
    sq = K.pointed-square
    left : (i : I) → lhs i ≡ lhs i1
    left i k = lhs (i ∨ k)
    right : (i : I) → rhs i1 ≡ rhs i
    right i k = rhs (i ∨ ~ k)
    moved : (i : I) → lhs i ≡ rhs i
    moved i = left i ∙ sq ∙ right i
    module S₀ = Total.SquareData (α i0) (β i0) (h i0) (v i0) (moved i0)
    ev : (a : typ A) (c : typ C) → M → typ ((B , f (pt A)) ⋀∙ (D , g (pt C)))
    ev a c m = m .fst (inr (a , c))
    through : (a : typ A) (c : typ C) → cong (ev a c) (moved i0) ≡ refl
    through a c = cong-∙ (ev a c) (left i0) (sq ∙ right i0)
      ∙ cong (refl ∙_) (cong-∙ (ev a c) sq (right i0) ∙ sym (rUnit refl)) ∙ sym (rUnit refl)
    module V = Seam.At (α i0) (β i0) (h i0) (v i0) (Grid.smash-square (f , refl) (g , refl)) (moved i0)
      (λ a c → Core.smash-square-core (f , refl) (g , refl) a c ∙ sym (through a c))
    move : S₀.Q ≡ S.Q
    move = (λ i → Total.SquareData.Q (α i) (β i) (h i) (v i) (moved i))
      ∙ cong (Total.SquareData.Q (α i1) (β i1) (h i1) (v i1))
        (cong (refl ∙_) (sym (rUnit sq)) ∙ sym (Cubical.Foundations.GroupoidLaws.lUnit sq))
    same-attaching : S.attachment .fst ≡ R.attach
    same-attaching = funExt λ { (inl _) → refl ; (inr _) → refl ; (push (inl tt) _) → refl
      ; (push (inr _) _) → refl ; (push (push (inl _) _) _) → refl
      ; (push (push (inr _) _) _) → refl ; (push (push (push tt _) _) _) → refl }
    codomain : S₀.Q ≡ cofib∙ R.attach
    codomain = move ∙ cong cofib∙ same-attaching

  mapping : (Z : Pointed ℓ) → Iso (N.Q →∙ Z) (cofib∙ R.attach →∙ Z)
  mapping Z = compIso (V.Into.mapping Z) (equivToIso (pathToEquiv (λ i → codomain i →∙ Z)))

  pure-equivalence : R.W.X.total ≃∙ cofib∙ R.attach
  pure-equivalence = (R.pure-total .fst , R.pure-is-equiv) , refl

  cartesian : (Z : Pointed ℓ) → Iso (N.Q →∙ Z) (R.W.X.total →∙ Z)
  cartesian Z = compIso (mapping Z) (invIso (post∘∙equiv pure-equivalence))
