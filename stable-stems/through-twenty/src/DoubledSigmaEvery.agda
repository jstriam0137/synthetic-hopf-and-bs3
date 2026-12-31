{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubledSigmaEvery where

-- Every member of ⟨σ,2σ,h⟩ has the same nonzero leading reading.
-- The entire extension on C(2σ) lifts to the first Adams stage:
-- its two cells have dimensions 53 and 61, so H⁴⁶ vanishes.
-- Recover the defining left nullhomotopy there and keep the original
-- right nullhomotopy. The second-stage calculation then applies.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; <→≢)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
open import BinaryTowerLES using (V; module Op)
open import StableProfiles using (R2)
open import StableTower using (T₁₂)
open import StableAugmentation using (module Origin)
import HopfWitnesses as H
import HopfReader
import EtaStarSquare
import Toda
open import SteenrodChains using (Chain)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import AdamsDoubleReadout as Read
import StableTimeline
import StableHopfReadings
import FourteenDoubles
import LiftRepresentatives
import EtaStarDetection
import EtaStarObservations
import EtaStarCone
import ConeRecovery
import TodaPostcomposition
import FourCell
open ST using (∣_∣₂)

module Compute (t : T₁₂) (σ₄₆ : S₊∙ 53 →∙ S₊∙ 46) (σ₅₃ : S₊∙ 60 →∙ S₊∙ 53)
  (m : ℕ) (bound : m < 15) (row : Chain) (h : S₊∙ (61 + m) →∙ S₊∙ 60) (sigma46 : HopfReader.At.Detects 46 8 53 σ₄₆)
  (sigma53 : HopfReader.At.Detects 53 8 60 σ₅₃) (suspended : EtaStarSquare.Test.Detects h) where
  open StableTimeline.Over t using (X₀; o₀; module B₀; X₁; o₁; module B₁; X₂; h₁)
  p = B₀.S.projection
  q = B₁.S.projection
  X = V (61 + m) X₀
  g = σ₅₃ ∘∙ EtaStarCone.two
  module E = EtaStarCone.Level.At σ₄₆ σ₅₃ h

  module Bracket = Toda.Triple σ₄₆ g h

  module K (u : S₊∙ 53 →∙ X₁) = EtaStarDetection.Over m bound row o₁ u σ₅₃ h

  module Given (b : X₂ →∙ EM∙ ℤ/2 (62 + m)) (lead : ∀ u → K.Leading u)
    (boundary : ∀ u → K.Boundary u b) where
    Detected : fst X → Type
    Detected x = T.∥ Σ[ v ∈ (S₊∙ (62 + m) →∙ X₂) ]
      Read.At.Reads (60 + m) v ∣ b ∣₂ × (∣ p ∘∙ (q ∘∙ v) ∣₂ ≡ x) ∥₁

    private
      module A = StableHopfReadings.Over.FirstSigma t σ₄₆
      module B = StableHopfReadings.Over.SecondSigma t σ₅₃ using (reads)
      module D = FourteenDoubles.Over t using (invisible₃; step₂)
      module M = EtaStarObservations.At o₁ using (lift)
      module Raise (l : E.Left) = Coordinates {L = B₀.E.coordinates} o₀ (E.extension l)
      module C = ConeRecovery.For g
      off = Initial.other-degree

      abstract
        bottom : A.A.Reads (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
        bottom e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

        clear : (l : E.Left) → Raise.CoordinateZero l
        clear l (0 , tt) = FourCell.At.gap g 45
          (off 59 44 (<→≢ (14 , refl))) (off 52 45 (<→≢ (6 , refl)))
          ∣ o₀ (0 , tt) ∘∙ E.extension l ∣₂
        clear l (suc _ , ())

      module With (u : S₊∙ 53 →∙ X₁) (e : p ∘∙ u ≡ σ₄₆) where
        module N = K u using (module Bracket; module E; Obstruction)
        module L = LiftRepresentatives.Along 59 q (u ∘∙ σ₅₃) using (realize)
        module Post = TodaPostcomposition.Along p u σ₄₆ e g h using (same)
        nz = A.reads sigma46 (idfun∙ X₀) bottom u (e ∙ sym (∘∙-idʳ σ₄₆))

        abstract
          fails : N.Obstruction
          fails x eq order = T.rec Empty.isProp⊥ (λ { ((v , r) , a) →
            T.rec Empty.isProp⊥ (λ { (w , live , d) →
              live (D.invisible₃ ∣ w ∣₂ (d ∙ cong (Op.twice (V 59 X₂)) a ∙ order)) })
              (D.step₂ v (B.reads sigma53 u nz v r)) }) (L.realize x eq)

        module At (k : N.E.Left) (r : E.Right) where
          module Test = N.Bracket (lead u) k r
          w = N.E.extension k
          c = N.E.coextension r

          abstract
            detect : (l : E.Left) → p ∘∙ w ≡ E.extension l →
              Detected ∣ E.extension l ∘∙ E.coextension r ∣₂
            detect l a = T.map (λ { (v , z) → v ,
              Test.reads b (boundary u) fails suspended v z ,
              cong ∣_∣₂ (cong (p ∘∙_) z ∙ sym (∘∙-assoc p w c)
                ∙ cong₂ _∘∙_ a (sym (Post.same r))) }) (M.lift m bound (w ∘∙ c))

      abstract
        restrict : (u : S₊∙ 53 →∙ X₁) (k : u ∘∙ g ≡ const∙ _ _)
          (l : E.Left) → p ∘∙ C.C.specified-extension u k ≡ E.extension l → p ∘∙ u ≡ σ₄₆
        restrict u k l square = cong (p ∘∙_) (sym (C.C.specified-extension-codomain u k))
          ∙ sym (∘∙-assoc p (C.C.specified-extension u k) C.C.quotient)
          ∙ cong (_∘∙ C.C.quotient) square ∙ E.extends l

        read : (l : E.Left) (r : E.Right) (v : C.C.Cofiber →∙ X₁) → p ∘∙ v ≡ E.extension l →
          C.Presentation v → Detected ∣ E.extension l ∘∙ E.coextension r ∣₂
        read l r v z (u , k , a) =
          With.At.detect u (restrict u k l (cong (p ∘∙_) a ∙ z)) k r l (cong (p ∘∙_) a ∙ z)

        one : (l : E.Left) (r : E.Right) → Detected ∣ E.extension l ∘∙ E.coextension r ∣₂
        one l r = T.rec T.squash₁ (λ { (v , z) → read l r v z (C.present v) })
          (Raise.merely-lift l (clear l))

    abstract
      detect : (x : fst X) → Bracket.InBracket x → Detected x
      detect x = T.rec T.squash₁ (λ { (l , r , e) → subst Detected e (one l r) })

import NuStarRow

module Nu (t : T₁₂) where
  open StableTimeline.Over t using (t₂; o₂; module R₂′)
  module A = Compute t H.σ₄₆ H.σ₅₃ 2 (12 , refl) (R2 9)
    H.ν₆₀ H.sigma46 H.sigma53 H.nu61
  open A.Given (o₂ (9 , tt)) (λ u → NuStarRow.On.leading u H.σ₅₃ H.ν₆₀)
    (λ _ → R₂′.incidence (snd t₂) (9 , tt)) public using (detect; Detected)
