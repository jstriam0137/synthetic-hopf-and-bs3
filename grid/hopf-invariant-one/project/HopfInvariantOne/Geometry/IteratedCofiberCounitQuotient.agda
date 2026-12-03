{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberCounitQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as Nat

module At {A B : Pointed₀} (f : A →∙ B) (r : ℕ) where
  private
    module F = C.PointedArrow f using (Cofiber; quotient; specified-extension; specified-extension-codomain)
    module R = C.PointedArrow (L.loopArrow r f) using (quotient; specified-extension-codomain)
    iso = Cone.pointedConeMappingIso f F.Cofiber
    unit = idfun∙ F.Cofiber
    cone = Iso.inv iso unit
    z = L.iterated-extension r f (cone .fst) (cone .snd)
    eps = L.iterated-counit r F.Cofiber
    w = L.omega r f
    quotient-value : cone .fst ≡ F.quotient
    quotient-value = sym (F.specified-extension-codomain (cone .fst) (cone .snd))
      ∙ cong (_∘∙ F.quotient) (Iso.sec iso unit) ∙ ∘∙-idʳ F.quotient
    universal : w ≡ eps ∘∙ L.suspendArrow r z
    universal = sym (∘∙-idʳ w) ∙ cong (_∘∙ w) (sym (Iso.sec iso unit)) ∙ L.evaluation r f (cone .fst) (cone .snd)
    looped-value : z ∘∙ R.quotient ≡ L.loopArrow r F.quotient
    looped-value = R.specified-extension-codomain (L.loopArrow r (cone .fst)) (L.iterated-null r f (cone .fst) (cone .snd))
      ∙ cong (L.loopArrow r) quotient-value
  abstract
    quotient-square : L.omega r f ∘∙ L.suspendArrow r R.quotient ≡ F.quotient ∘∙ L.iterated-counit r B
    quotient-square = cong (_∘∙ L.suspendArrow r R.quotient) universal
      ∙ ∘∙-assoc eps (L.suspendArrow r z) (L.suspendArrow r R.quotient)
      ∙ cong (eps ∘∙_) (sym (Nat.suspend-comp r z R.quotient) ∙ cong (L.suspendArrow r) looped-value)
      ∙ sym (Nat.counit-natural r F.quotient)
