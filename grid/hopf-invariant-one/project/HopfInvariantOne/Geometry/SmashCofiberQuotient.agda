{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberQuotient where

-- The explicit mapping comparison preserves the actual quotient maps
-- as full pointed maps for arbitrary targets. This uses both untruncated
-- adjunction inverse laws, rather than a homogeneous-target extensionality
-- principle. The comparison's inverse laws are a separate naturality task.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashCofiber as Comparison

module Construction {ℓ : Level} {A A' : Pointed ℓ}
  (f : A →∙ A') (B : Pointed ℓ) where

  Source : Pointed ℓ
  Source = cofib∙ ((f ⋀→∙ idfun∙ B) .fst)

  Target : Pointed ℓ
  Target = cofib∙ (f .fst) ⋀∙ B

  quotient-smash : A' ⋀∙ B →∙ Target
  quotient-smash = Cof.PointedArrow.quotient f ⋀→∙ idfun∙ B

  module ForTarget (Z : Pointed ℓ) (u : Target →∙ Z) where

    curried : cofib∙ (f .fst) →∙ (B →∙ Z ∙)
    curried = Iso.inv (Smash.adjunctionIso (cofib∙ (f .fst)) B Z) u

    cone : Cone.PointedCone f (B →∙ Z ∙)
    cone = Iso.inv (Cone.pointedConeMappingIso f (B →∙ Z ∙)) curried

    transformed-cone : Cone.PointedCone (f ⋀→∙ idfun∙ B) Z
    transformed-cone = Iso.fun (Comparison.coneSmashIso f B Z) cone

    mapped : Source →∙ Z
    mapped = Iso.fun (Comparison.cofiberSmashMappingIso f B Z) u

    full-cone-roundtrip :
      Iso.inv (Cone.pointedConeMappingIso (f ⋀→∙ idfun∙ B) Z) mapped
        ≡ transformed-cone
    full-cone-roundtrip =
      Iso.ret (Cone.pointedConeMappingIso (f ⋀→∙ idfun∙ B) Z) transformed-cone

    private
      cone-codomain : cone .fst ≡ curried ∘∙ Cof.PointedArrow.quotient f
      cone-codomain =
        sym (Cof.PointedArrow.specified-extension-codomain f (cone .fst) (cone .snd))
        ∙ cong (_∘∙ Cof.PointedArrow.quotient f)
            (Iso.sec (Cone.pointedConeMappingIso f (B →∙ Z ∙)) curried)

    quotient-square : mapped ∘∙ Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B)
      ≡ u ∘∙ quotient-smash
    quotient-square =
      Cof.PointedArrow.specified-extension-codomain (f ⋀→∙ idfun∙ B)
        (transformed-cone .fst) (transformed-cone .snd)
      ∙ cong Smash.uncurry cone-codomain
      ∙ sym (Smash.uncurry-precompose (Cof.PointedArrow.quotient f) curried)
      ∙ cong (_∘∙ quotient-smash)
          (Iso.sec (Smash.adjunctionIso (cofib∙ (f .fst)) B Z) u)

  forward-quotient : Comparison.Comparison.forward f B
      ∘∙ Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B)
    ≡ quotient-smash
  forward-quotient = ForTarget.quotient-square Target (idfun∙ Target)
    ∙ ∘∙-idʳ quotient-smash
