{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ImageQuotientMap where

-- A commuting square of actual additive homomorphisms induces an
-- additive homomorphism on their genuine image quotients.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.QuotientImage as QI

module Construction {ℓ} (A₀ A₁ B₀ B₁ : AbGroup ℓ)
  (a : AbGroupHom A₀ A₁) (b : AbGroupHom B₀ B₁)
  (lower : AbGroupHom A₀ B₀) (upper : AbGroupHom A₁ B₁)
  (commutes : (x : A₀ .fst) → b .fst (lower .fst x) ≡ upper .fst (a .fst x)) where
  module Source = QI.ImageQuotient A₀ A₁ a
  module Target = QI.ImageQuotient B₀ B₁ b
  private
    module A = AbGroupStr (A₁ .snd)
    module B = AbGroupStr (B₁ .snd)

  preserves-difference : (x y : A₁ .fst)
    → upper .fst (x A.- y) ≡ upper .fst x B.- upper .fst y
  preserves-difference x y = IsGroupHom.pres· (upper .snd) x (A.- y)
    ∙ cong (B._+_ (upper .fst x)) (IsGroupHom.presinv (upper .snd) y)

  preserves-relation : (x y : A₁ .fst) → Source.Relation x y
    → Target.Relation (upper .fst x) (upper .fst y)
  preserves-relation x y = PT.map λ { (z , witness) → lower .fst z ,
    commutes z ∙ cong (upper .fst) witness ∙ preserves-difference x y }

  map : Source.Quotient .fst → Target.Quotient .fst
  map = SQ.rec Target.Qg.is-set (λ x → Target.class (upper .fst x))
    (λ x y relation → SQ.eq/ (upper .fst x) (upper .fst y) (preserves-relation x y relation))

  map-additive : (x y : Source.Quotient .fst)
    → map (x Source.Qg.+ y) ≡ map x Target.Qg.+ map y
  map-additive = SQ.elimProp2 (λ _ _ → Target.Qg.is-set _ _)
    (λ x y → cong Target.class (IsGroupHom.pres· (upper .snd) x y))

  hom : AbGroupHom Source.Quotient Target.Quotient
  hom = map , makeIsGroupHom map-additive

  on-class : (x : A₁ .fst) → map (Source.class x) ≡ Target.class (upper .fst x)
  on-class x = refl
