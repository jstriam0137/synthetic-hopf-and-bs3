{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianCofiberIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashTotalConeData as Sq
import HopfInvariantOne.Geometry.SmashFactorNaturality as Core
import HopfInvariantOne.Geometry.PointedPushout as Push
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box
import HopfInvariantOne.Continuation.CartesianCofiberChange as Change
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart

module Both {ℓ : Level} {A B C D : Type ℓ} (f : A → B) (g : C → D) where
  private
    module F = Change.Terminal f
    module G = Change.Terminal g
    module X = Cart.At f g
    module L = Cart.Natural f g F.! (idfun D)
    module R = Cart.Natural f g (idfun B) G.!
    id-cofib : {A B : Type ℓ} (f : A → B) →
      Change.Factor.change∙ f (idfun B) ≡ idfun∙ (cofib∙ f)
    id-cofib f = ΣPathP ((funExt λ
      { (inl tt) → refl ; (inr b) → refl ; (push a i) → refl }) , refl)
    left = ≃∙map F.suspension ⋀→∙ idfun∙ (cofib∙ g)
    right = idfun∙ (cofib∙ f) ⋀→∙ ≃∙map G.suspension
    δL = Cof.connecting∙ f ⋀→∙ idfun∙ (cofib∙ g)
    δR = idfun∙ (cofib∙ f) ⋀→∙ Cof.connecting∙ g

    left-factor : δL ≡ left ∘∙ L.M.tensor-map
    left-factor = cong₂ _⋀→∙_ (sym F.connecting)
      (sym (∘∙-idʳ _ ∙ id-cofib g))
      ∙ ⋀→∙-comp _ (≃∙map F.suspension) _ (idfun∙ (cofib∙ g))

    right-factor : δR ≡ right ∘∙ R.M.tensor-map
    right-factor = cong₂ _⋀→∙_ (sym (∘∙-idʳ _ ∙ id-cofib f))
      (sym G.connecting) ∙ ⋀→∙-comp _ (idfun∙ (cofib∙ f)) _ (≃∙map G.suspension)

  left-incidence : δL ∘∙ X.forward ≡ (left ∘∙ L.Y.forward) ∘∙ L.M.total-map
  left-incidence = cong (_∘∙ X.forward) left-factor ∙ ∘∙-assoc left L.M.tensor-map X.forward
    ∙ cong (left ∘∙_) L.commutes ∙ sym (∘∙-assoc left L.Y.forward L.M.total-map)

  right-incidence : δR ∘∙ X.forward ≡ (right ∘∙ R.Y.forward) ∘∙ R.M.total-map
  right-incidence = cong (_∘∙ X.forward) right-factor ∙ ∘∙-assoc right R.M.tensor-map X.forward
    ∙ cong (right ∘∙_) R.commutes ∙ sym (∘∙-assoc right R.Y.forward R.M.total-map)

-- Map from the cartesian model into the actual pointed staircase square.
-- On the common corner its specified interchange is used even on pure pairs.
module Native {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  module S = Sq.Smash f g
  module X = Box.At (f .fst) (g .fst)

  latching : X.Latch → typ (Push.PointedPushout (idfun∙ A ⋀→∙ g) (f ⋀→∙ idfun∙ C))
  latching (inl (a , d)) = inl (inr (a , d))
  latching (inr (b , c)) = inr (inr (b , c))
  latching (push (a , c) i) = push (inr (a , c)) i

  quotient-square : (x : X.Latch) → inr (X.attach x) ≡ S.attachment .fst (latching x)
  quotient-square (inl _) = refl
  quotient-square (inr _) = refl
  quotient-square (push (a , c) i) j = Core.smash-square-core f g a c (~ j) i

  comparison : X.total →∙ S.Q
  comparison = Cof.cofiber-map∙ X.attach (S.attachment .fst) latching inr quotient-square

  connecting-square : Cof.connecting∙ (S.attachment .fst) ∘∙ comparison
    ≡ suspFun∙ latching ∘∙ Cof.connecting∙ X.attach
  connecting-square = Cof.connecting-natural∙ X.attach (S.attachment .fst) latching inr quotient-square
