{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedLowStage where

-- The common projection of the modified fourth stage to the fibre
-- of the first two third-stage observations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
open import MarkedSecondLayer using (O) renaming (low to trunc)
open import LoopFiberBoundary using (proj)
import PointedProjectionMono as M
import TwentyRelativeDomain

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  module C = TwentyRelativeDomain.On false X o
  low : X →∙ O
  fst low x = fst (o (0 , tt)) x , fst (o (1 , tt)) x
  snd low j = snd (o (0 , tt)) j , snd (o (1 , tt)) j

  cut : C.next →∙ fiber∙ low
  fst cut y = fst (fst y) , λ i → snd y i (0 , tt) , snd y i (1 , tt)
  snd cut j = pt X , λ i →
    lUnit (snd (o (0 , tt))) (~ j) i , lUnit (snd (o (1 , tt))) (~ j) i

  abstract
    reads : proj low ∘∙ cut ≡ C.p ∘∙ C.projection
    reads = refl

    mono : {T : Pointed₀} → isConnected 52 (typ T) → (u v : T →∙ fiber∙ low) →
      proj low ∘∙ u ≡ proj low ∘∙ v → u ≡ v
    mono {T} c = M.mono {T} {X} {O} 52 c (isOfHLevelPlus 2 trunc) low

    unique : {T : Pointed₀} → isConnected 52 (typ T) → (u v : T →∙ fiber∙ low) →
      proj low ∘∙ u ≡ proj low ∘∙ v → T.∥ u ≡ v ∥₁
    unique c u v e = T.∣ mono c u v e ∣₁
