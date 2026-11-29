{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ClassWordWitness where

-- Residues are witnessed by representatives and chosen lifts in the
-- extension produced by that same representative.  Their base point
-- transport is explicit; the choices are only propositionally truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class
import SyntheticGeometry.BS3.LowerGeometry.ExtensionWords as L
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

module Witnesses {ℓG ℓI ℓY : Level} (G : Group ℓG) (a c : G .fst)
  {I : Type ℓI} (words : I → W.Word)
  (Y : Pointed ℓY) (level-Y : isOfHLevel 4 (typ Y)) where
  BG : Pointed ℓG
  BG = EM.EM₁ G , EM.embase
  Classes : Type (ℓ-max ℓG ℓY)
  Classes = ST.∥ (typ BG → typ Y) ∥₂

  witness : Classes → (I → Double (pt Y)) → Type (ℓ-max ℓI (ℓ-max ℓG ℓY))
  witness z d = PT.∥ Σ[ f ∈ (BG →∙ Y) ]
    (ST.∣ f .fst ∣₂ ≡ z) ×
      (Σ[ s ∈ L.Lifts (FromClass.bundle G (typ Y) level-Y (f .fst)) a c ]
        ((i : I) → Σ[ k ∈ Double (f .fst EM.embase) ]
          L.has s (words i) k × (carry (f .snd) k ≡ d i))) ∥₁

  module Values
    (relations : (i : I) → W.value G a c (words i) ≡ GroupStr.1g (G .snd))
    (connected : isConnected 3 (typ Y)) where
    exists-values : (z : Classes) → PT.∥ Σ[ d ∈ (I → Double (pt Y)) ] witness z d ∥₁
    exists-values = ST.elim (λ _ → isProp→isSet PT.squash₁) representative
      where
      representative : (f : typ BG → typ Y)
        → PT.∥ Σ[ d ∈ (I → Double (pt Y)) ] witness ST.∣ f ∣₂ d ∥₁
      representative f = Tr.rec PT.squash₁ choose-point
        (isConnectedPath 1 (isConnectedSubtr 2 1 connected) (f EM.embase) (pt Y) .fst)
        where
        e = FromClass.bundle G (typ Y) level-Y f
        module E = Class.Extension G (typ Y) level-Y f using (surjects)
        choose-point : f EM.embase ≡ pt Y
          → PT.∥ Σ[ d ∈ (I → Double (pt Y)) ] witness ST.∣ f ∣₂ d ∥₁
        choose-point p = PT.rec PT.squash₁
          (λ { (u , hu) → PT.map
            (λ { (v , hv) →
              let s : L.Lifts e a c
                  s = L.lifts u v hu hv
                  k : (i : I) → Σ[ k ∈ Double (f EM.embase) ] vert e .fst k ≡ L.read s (words i)
                  k = λ i → fiber-at-unit e (L.read s (words i)) (L.over s (words i) ∙ relations i)
              in (λ i → carry p (k i .fst)) ,
                PT.∣ (f , p) , refl , s , (λ i → k i .fst , sym (k i .snd) , refl) ∣₁ })
            (E.surjects connected c) }) (E.surjects connected a)
