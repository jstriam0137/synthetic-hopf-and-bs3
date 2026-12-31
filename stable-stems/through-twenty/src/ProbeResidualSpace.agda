{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeResidualSpace where

-- The 61-connected fibre records the higher coordinates.
-- The three middle tracks over its base are null for dimensional reasons.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (K; coordinates; module I)
open import ProbeRotationColumns using (M; d)
open import LoopFiberBoundary using (proj)
import MarkedLowStage
import ProbeMiddleRotation

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  open ProbeMiddleRotation.Over X o public using (F; High; Middle; restore; rotate; capture)

  module From (A : Pointed₀) (c : isConnected 61 (typ A)) (β : A →∙ F) where
    Z : Type
    Z = Σ[ a ∈ typ A ] Σ[ s ∈ typ I.Z ] High (fst β a) s

    abstract
      connected : isConnected 61 Z
      connected = connected-sigma 61 c (λ a → connected-sigma 61
        (isConnectedSubtr 61 3 (isConnectedKn 62)) (λ s → finite-product-connected 61 _
          (λ i → isConnectedPath 61 (conn i) _ _)))
        where
        conn : (i : Fin 5) → isConnected 62 (typ (K (suc (d (5 + fst i)))))
        conn (0 , tt) = isConnectedSubtr 62 2 (isConnectedEM 63)
        conn (1 , tt) = isConnectedEM 61
        conn (2 , tt) = isConnectedSubtr 62 2 (isConnectedEM 63)
        conn (3 , tt) = isConnectedSubtr 62 3 (isConnectedEM 64)
        conn (4 , tt) = isConnectedSubtr 62 3 (isConnectedEM 64)

    private
      y : A →∙ X
      y = proj low ∘∙ β

      abstract
        nullify : (n : ℕ) (f : X →∙ K n) (l : isOfHLevel 61 (typ (K n))) →
          (a : typ A) → fst f (fst y a) ≡ pt (K n)
        nullify n f l a = cong (λ k → fst k a)
          (isConnected→∙ {A = A} {B = K n} 61 0 c l (f ∘∙ y) (const∙ _ _))

    μ : (a : typ A) → Middle (fst β a)
    μ a = nullify 53 (o (2 , tt)) (isOfHLevelPlus 6 (hLevelEM ℤ/2 53)) a ,
      nullify 54 (o (3 , tt)) (isOfHLevelPlus 5 (hLevelEM ℤ/2 54)) a ,
      nullify 55 (o (4 , tt)) (isOfHLevelPlus 4 (hLevelEM ℤ/2 55)) a

    σ : Z → typ C.next
    σ (a , s , h) = restore (fst β a) (μ a) s h

    ρ : Z × typ M → typ C.next
    ρ r = rotate (σ (fst r)) (snd r)

    abstract
      onto : (z : typ C.next) (a : typ A) → fst cut z ≡ fst β a →
        Σ[ r ∈ Z × typ M ] ρ r ≡ z
      onto z a p = let u = capture z (fst β a) p (μ a) in
        ((a , fst u , fst (snd u)) , fst (snd (snd u))) , snd (snd (snd u))
