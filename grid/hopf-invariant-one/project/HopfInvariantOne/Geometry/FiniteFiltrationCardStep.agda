{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteFiltrationCardStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-·ˡ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; Ker; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.FiniteSubquotientCardinality as Card
import HopfInvariantOne.Geometry.FiniteFiltrationLayerBound as Bound

module At (G : AbGroup ℓ-zero) (n : ℕ) {W X Y Z : Pointed₀} (f : W →∙ X) (g : X →∙ Y) (h : Y →∙ Z)
  (V : AbGroup ℓ-zero) (view : AbGroupHom V (coHomRedGr (suc n) G Y)) where
  d = suc n
  module L = Bound.Layer G n f g h
  before = compGroupHom view L.M.E⁺.restriction
  K : AbGroup ℓ-zero
  K = Group→AbGroup (kerGroup before) λ a b → kerGroup≡ before (AbGroupStr.+Comm (V .snd) (a .fst) (b .fst))
  see : AbGroupHom K L.A
  see .fst a = view .fst (a .fst)
  see .snd = makeIsGroupHom λ a b → IsGroupHom.pres· (view .snd) (a .fst) (b .fst)

  later : Iso (Ker see) (Ker view)
  Iso.fun later ((x , b) , p) = x , p
  Iso.inv later (x , p) = (x , cong (L.M.E⁺.restriction .fst) p ∙ IsGroupHom.pres1 (L.M.E⁺.restriction .snd)) , p
  Iso.sec later z = Σ≡Prop (λ _ → ST.squash₂ _ _) refl
  Iso.ret later z = Σ≡Prop (λ _ → ST.squash₂ _ _) (kerGroup≡ before refl)

  module Size (k : isFinSet (K .fst)) (a : isFinSet (L.A .fst))
    (v : isFinSet (Ker view)) (c : isFinSet (L.C.Homology .fst))
    (extends : (x : V .fst) → isInIm L.N.E.restriction (view .fst x)) where
    module S = Card.At {X = K} {C = L.A} see k a
    piece : card (_ , S.image) ≤ card (_ , c)
    piece = S.covered {H = L.C.Homology} L.forget c λ x → PT.rec PT.squash₁
      λ { ((y , previous) , e) → subst (isInIm L.forget) e
        (L.covers-filtration-piece (view .fst y) previous (extends y)) }

    upper : card (_ , k) ≤ card (_ , v) · card (_ , c)
    upper = subst (λ j → j ≤ card (_ , v) · card (_ , c)) (sym S.size)
      (subst (λ j → card (_ , S.kernel) · card (_ , S.image) ≤ j · card (_ , c))
        (cardEquiv (_ , S.kernel) (_ , v) PT.∣ isoToEquiv later ∣₁) (≤-·ˡ {k = card (_ , S.kernel)} piece))
