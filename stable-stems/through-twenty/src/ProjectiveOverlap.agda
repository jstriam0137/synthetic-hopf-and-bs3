{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProjectiveOverlap where

-- Σ⁴⁰(CP∞ × CP∞) has no odd cohomology for any coefficient
-- group.  We only use connectivity and truncation of the target,
-- so the same statement applies directly to coefficient fibres.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import Cubical.HITs.Truncation as Tr
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-constant)
open import StemSeven.EvenProjective using (X; o; odd; degree)
import EvenProjectivePair

B : Pointed₀
B = (X × X) , (o , o)

stage : ℕ → Pointed₀
stage zero = B
stage (suc n) = Susp∙ (typ (stage n))

O = stage 40

abstract
  clear : (n k : ℕ) (Y : Pointed₀) → isConnected (n + degree k) (typ Y) →
    isOfHLevel (suc (n + degree k)) (typ Y) →
    (f : stage n →∙ Y) → T.∥ f ≡ const∙ _ _ ∥₁
  clear zero k Y c l f = T.map (λ h → constantPointed≡ f (funExt λ { (x , z) → h x z ∙ snd f }))
    (EvenProjectivePair.vanish k (typ Y) c l (λ x z → fst f (x , z)))
  clear (suc n) k Y c l f = T.map (λ e → sym (Iso.sec a f)
    ∙ cong (Iso.fun a) e ∙ adjoint-constant (stage n) Y)
    (clear n k (Ω Y) (isConnectedPath (n + degree k) c _ _)
      (isOfHLevelPath' (suc (n + degree k)) l _ _) (Iso.inv a f))
    where
    a : Iso (stage n →∙ Ω Y) (stage (suc n) →∙ Y)
    a = ΩSuspAdjointIso {A = stage n} {B = Y}

  binary : (k : ℕ) (u : O →∙ EM∙ ℤ/2 (40 + odd k)) → T.∥ u ≡ const∙ _ _ ∥₁
  binary k = clear 40 k _ (isConnectedEM (40 + odd k)) (hLevelEM ℤ/2 _)

  integral : (k : ℕ) (u : O →∙ coHomK-ptd (40 + odd k)) → T.∥ u ≡ const∙ _ _ ∥₁
  integral k = clear 40 k _ (isConnectedKn (39 + odd k)) (Tr.isOfHLevelTrunc _)
