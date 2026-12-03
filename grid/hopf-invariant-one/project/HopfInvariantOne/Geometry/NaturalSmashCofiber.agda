{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalSmashCofiber where

-- Canonical smash/cofiber equivalences represented by the explicit
-- untruncated mapping isomorphism. Actual target naturality proves both
-- inverse laws. The full pointed quotient equations hold in both orders.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; ⋀comm→∙; ⋀CommIso)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.PointedYoneda as Yoneda
import HopfInvariantOne.Geometry.SmashCofiber as Mapping
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Natural
import HopfInvariantOne.Geometry.SmashCofiberQuotient as Quotient
import HopfInvariantOne.Geometry.SmashCofiberRightQuotient as RightQuotient

module Left {ℓ : Level} {A A' : Pointed ℓ} (f : A →∙ A') (B : Pointed ℓ) where
  private
    module Q = Quotient.Construction f B
    module Y = Yoneda.Construction Q.Source Q.Target
      (Mapping.cofiberSmashMappingIso f B) (Natural.cofiber-smash-postcompose f B)

  open Y public using (forward; backward; equivalence; backward-forward;
    forward-backward; represents; inverse-represents)

  forward-quotient : forward ∘∙ Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B)
    ≡ Cof.PointedArrow.quotient f ⋀→∙ idfun∙ B
  forward-quotient = Q.forward-quotient

  backward-quotient : backward ∘∙ (Cof.PointedArrow.quotient f ⋀→∙ idfun∙ B)
    ≡ Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B)
  backward-quotient =
    sym (cong (backward ∘∙_) forward-quotient)
    ∙ sym (∘∙-assoc backward forward (Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B)))
    ∙ cong (_∘∙ Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B)) backward-forward
    ∙ ∘∙-idʳ (Cof.PointedArrow.quotient (f ⋀→∙ idfun∙ B))

module Right {ℓ : Level} (A : Pointed ℓ) {B B' : Pointed ℓ} (g : B →∙ B') where
  private
    module Q = RightQuotient.Construction A g
    module L = Left g A

  equivalence : cofib∙ ((idfun∙ A ⋀→∙ g) .fst) ≃∙ (A ⋀∙ cofib∙ (g .fst))
  equivalence = compEquiv∙ (compEquiv∙ Q.swap-equivalence L.equivalence)
    (isoToEquiv ⋀CommIso , refl)

  forward : cofib∙ ((idfun∙ A ⋀→∙ g) .fst) →∙ (A ⋀∙ cofib∙ (g .fst))
  forward = ≃∙map equivalence

  forward-agrees : forward ≡ Q.forward
  forward-agrees = refl

  forward-quotient : forward ∘∙ Cof.PointedArrow.quotient (idfun∙ A ⋀→∙ g)
    ≡ idfun∙ A ⋀→∙ Cof.PointedArrow.quotient g
  forward-quotient = Q.forward-quotient

  backward : A ⋀∙ cofib∙ (g .fst) →∙ cofib∙ ((idfun∙ A ⋀→∙ g) .fst)
  backward = ≃∙map (invEquiv∙ equivalence)

  backward-forward : backward ∘∙ forward ≡ idfun∙ _
  backward-forward = ≃∙→ret/sec∙ equivalence .fst

  forward-backward : forward ∘∙ backward ≡ idfun∙ _
  forward-backward = ≃∙→ret/sec∙ equivalence .snd

  backward-quotient : backward ∘∙ (idfun∙ A ⋀→∙ Cof.PointedArrow.quotient g)
    ≡ Cof.PointedArrow.quotient (idfun∙ A ⋀→∙ g)
  backward-quotient =
    sym (cong (backward ∘∙_) forward-quotient)
    ∙ sym (∘∙-assoc backward forward (Cof.PointedArrow.quotient (idfun∙ A ⋀→∙ g)))
    ∙ cong (_∘∙ Cof.PointedArrow.quotient (idfun∙ A ⋀→∙ g)) backward-forward
    ∙ ∘∙-idʳ (Cof.PointedArrow.quotient (idfun∙ A ⋀→∙ g))
