{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeTwoSquareDetection where

-- Every positive-dimensional sphere map of integer degree +2 has
-- a nonzero reduced Sq^1 on its actual mapping cone. Degree classifies
-- sphere maps only up to truncated equality, so the final witness is
-- appropriately offered under propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Nat hiding (iter)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Int.Base using (pos) renaming (_+_ to _+ℤ_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.S1.Base using (S¹; loop)
open import Cubical.HITs.S1.Properties using (IsoFunSpaceS¹)
open import Cubical.HITs.Sn.Degree using (degree; degreeIdfun; degreeHom; degreeSusp; degree∥₂Iso)
open import Cubical.Homotopy.Group.Base using (∙Π)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.MooreProjectiveComparison as M
import HopfInvariantOne.Geometry.MooreSquareDetection as W
import HopfInvariantOne.Geometry.SphericalInitialLifts as L

doubling : (n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
doubling n = ∙Π (idfun∙ (S₊∙ (suc n))) (idfun∙ (S₊∙ (suc n)))

degree-two : (n : ℕ) → degree (suc n) (doubling n .fst) ≡ pos 2
degree-two n = degreeHom (idfun∙ (S₊∙ (suc n))) (idfun∙ (S₊∙ (suc n)))
  ∙ cong₂ _+ℤ_ (degreeIdfun (suc n)) (degreeIdfun (suc n))

circle-comparison : doubling 0 .fst ≡ M.twice
circle-comparison = isoFunInjective IsoFunSpaceS¹ _ _ (ΣPathP (refl , cong₂ _∙_ cancel cancel))
  where
  cancel : (refl ∙∙ loop ∙∙ refl) ≡ loop
  cancel = doubleCompPath-elim refl loop refl ∙ sym (rUnit (refl ∙ loop)) ∙ sym (lUnit loop)

iter-degree : (r : ℕ) → degree (suc (r + 0)) (W.Attachment.iter r) ≡ pos 2
iter-degree zero = cong (degree 1) (sym circle-comparison) ∙ degree-two 0
iter-degree (suc r) = sym (degreeSusp (suc (r + 0)) (W.Attachment.iter r)) ∙ iter-degree r

Detected : (n : ℕ) (f : S₊ (suc n) → S₊ (suc n)) → Type₀
Detected n f = Witness (cofib∙ f) (suc n) 1 (suc-≤-suc zero-≤)

private
  aligned : (r : ℕ) → Detected (r + 0) (W.Attachment.iter r)
  aligned r = subst (λ { (d , b) → Witness (cofib∙ (W.Attachment.iter r)) d 1 b })
    (Σ≡Prop (λ _ → isProp≤) (+-suc r 0)) (W.Suspended.persists r)

  For : ℕ → Type₀
  For n = (f : S₊ (suc n) → S₊ (suc n)) → degree (suc n) f ≡ pos 2 → PT.∥ Detected n f ∥₁

  stage : (r : ℕ) → For (r + 0)
  stage r f d = PT.map (λ eq → subst (Detected (r + 0)) eq (aligned r))
    (Iso.fun ST.PathIdTrunc₀Iso (isoFunInjective (degree∥₂Iso (r + 0)) ST.∣ W.Attachment.iter r ∣₂ ST.∣ f ∣₂
      (iter-degree r ∙ sym d)))

all-degree-two : (n : ℕ) → For n
all-degree-two n = subst For (+-zero n) (stage n)

first-stage-degree-two : (k : ℕ) → PT.∥ Detected (suc k) (L.Initial.twice k .fst) ∥₁
first-stage-degree-two k = all-degree-two (suc k) (L.Initial.twice k .fst) (degree-two (suc k))
