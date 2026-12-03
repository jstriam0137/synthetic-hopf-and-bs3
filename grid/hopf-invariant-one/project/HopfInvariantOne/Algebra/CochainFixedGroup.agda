{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CochainFixedGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC

module Fixed {G : AbGroup ℓ-zero} (p : AbGroupHom G G) where
  module A = AbGroupStr (G .snd)
  Point = Σ[ x ∈ G .fst ] p .fst x ≡ x
  same : ∀ {u v : Point} → u .fst ≡ v .fst → u ≡ v
  same = Σ≡Prop (λ _ → A.is-set _ _)
  group : AbGroup ℓ-zero
  group = makeAbGroup {G = Point} (A.0g , IsGroupHom.pres1 (p .snd))
    (λ u v → A._+_ (u .fst) (v .fst) , IsGroupHom.pres· (p .snd) (u .fst) (v .fst) ∙ cong₂ A._+_ (u .snd) (v .snd))
    (λ u → A.- (u .fst) , IsGroupHom.presinv (p .snd) (u .fst) ∙ cong A.-_ (u .snd))
    (isSetΣ A.is-set (λ _ → isProp→isSet (A.is-set _ _)))
    (λ u v w → same (A.+Assoc _ _ _)) (λ u → same (A.+IdR _)) (λ u → same (A.+InvR _)) (λ u v → same (A.+Comm _ _))

  incl : AbGroupHom group G
  incl = fst , makeIsGroupHom (λ _ _ → refl)
  project : (∀ x → p .fst (p .fst x) ≡ p .fst x) → AbGroupHom G group
  project h .fst x = p .fst x , h x
  project h .snd = makeIsGroupHom (λ x y → same (IsGroupHom.pres· (p .snd) x y))

