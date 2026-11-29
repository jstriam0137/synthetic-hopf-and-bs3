{-# OPTIONS --safe --cubical --guardedness #-}

module BrunerieDiagnostic.Normalize where

-- Reconstruct the computational representative eta_3' explicitly, then
-- evaluate the upstream integer-valued homomorphism on it.  The final
-- equality is checked by reduction (refl), not by importing its theorem.
--
-- The representative is from Ljungstrom and Mortberg's DirectProof.agda,
-- Cubical commit c37782bb4e382dc41035e0970409a0c17b55e6ce (MIT license).
-- It is a simplified Brunerie number, not raw normalization of the
-- original cohomological Brunerie number and not yet a comparison with
-- the finite-carrier Hopf construction in the user's archive.

open import Cubical.Foundations.Prelude using (_≡_; refl; _∙_; funExt; cong)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Sigma.Base using (fst; snd; _,_)
open import Cubical.Data.Sigma.Properties using (ΣPathP)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.HITs.S1 using (S¹; base)
import Cubical.HITs.S2 as S2
open import Cubical.HITs.Susp using (Susp; north; toSusp)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.Homotopy.Group.Pi4S3.DirectProof as Direct

join-image : (join S¹ S¹ , inl base) →∙ (Susp S2.S² , north)
fst join-image (inl x) = north
fst join-image (inr x) = north
fst join-image (push a b i) =
  (toSusp (S2.S² , S2.base) (S2.S¹×S¹→S² a b)
   ∙ toSusp (S2.S² , S2.base) (S2.S¹×S¹→S² a b)) i
snd join-image = refl

representative-agreement : join-image ≡ Direct.η₃'-raw
representative-agreement =
  ΣPathP
    (funExt (λ { (inl x) → refl
               ; (inr x) → refl
               ; (push a b i) → refl }) , refl)

computedBrunerie : ℤ
computedBrunerie = fst Direct.computer ∣ join-image ∣₂

computation-agreement : computedBrunerie ≡ fst Direct.computer Direct.η₃'
computation-agreement =
  cong (λ f → fst Direct.computer ∣ f ∣₂) representative-agreement

-- negsuc 1 is the canonical integer constructor for -2.
normalization : computedBrunerie ≡ negsuc 1
normalization = refl

normalization-absolute : abs computedBrunerie ≡ 2
normalization-absolute = refl

-- An independent calibration: the chosen positive generator maps to +1.
generator-calibration : fst Direct.computer Direct.1∈π₃*S³' ≡ pos 1
generator-calibration = refl
