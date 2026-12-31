{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarDetection where

-- A lift over the actual Toda bracket ⟨σ,2σ,h⟩. The row test can
-- use either Sq² or Sq⁴, and keeps both choices of nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import SteenrodChains using (Chain)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import StableProfiles using (P1)
open import AdamsStage using (Spots; module State)
import AdamsDoubleReadout as Read
import EtaStarCone
import EtaStarObservations
import EtaStarSquare
import EvaluateLift
open ST using (∣_∣₂)

module Over (m : ℕ) (bound : m < 15) (row : Chain) {X : Pointed₀} (o : Spots P1 44 X)
  (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53) (h : S₊∙ (61 + m) →∙ S₊∙ 60) where
  module A = State P1 44 X o
  module E = EtaStarCone.Level.At u a h
  private module V = EvaluateLift.At A.S.q using (module On; Boundary; Y; p)
  module K = Read.At (60 + m) using (Reads)
  open V using (Y; p)
  open E using (Left; Right; extension; coextension)
  open E.Character A.S.q public using (Obstruction)
  open EtaStarSquare.Test h public using (Detects)

  TwiceZero : Type
  TwiceZero = EtaStarCone.Twice {X} ∣ u ∘∙ a ∣₂ ≡ 1π' 60

  Observation = Y →∙ EM∙ ℤ/2 (62 + m)
  Boundary : Observation → Type
  Boundary b = V.Boundary (62 + m) ∣ b ∣₂ (A.E.expression (18 + m) row)

  Witness : Observation → Type
  Witness b = Σ[ v ∈ (S₊∙ (62 + m) →∙ Y) ] K.Reads v ∣ b ∣₂ ×
    (Σ[ l ∈ Left ] Σ[ r ∈ Right ] p ∘∙ v ≡ extension l ∘∙ coextension r)

  Leading : Type
  Leading = (r : Right) → (z : EtaStarSquare.At.Over.A.Cofiber u a h r →∙ A.E.L) →
    coHomFun∙ (63 + m) z (A.E.expression (18 + m) row) ≡
    Sq.SqRed⁺ 61 (2 + m) (coHomFun∙ 61 z (A.E.fundamental 4))

  module Bracket (lead : Leading) (l : Left) (r : Right) where
    private
      module N = EtaStarObservations.At o using (module For; lift)
      module W = EtaStarSquare.At.Over u a h r using (detects)
      w = extension l
      c = coextension r

    abstract
      reads : (b : Observation) → Boundary b → Obstruction → Detects →
        (v : S₊∙ (62 + m) →∙ Y) → p ∘∙ v ≡ w ∘∙ c → K.Reads v ∣ b ∣₂
      reads b bd obs sq v e = F.detects (62 + m) ∣ b ∣₂ (A.E.expression (18 + m) row) bd
        (λ zero → W.detects sq (coHomFun∙ 61 F.evaluate (A.E.fundamental 4))
          (λ z → N.For.nonzero u a h obs l (sym (F.restrict 61 (A.E.fundamental 4)) ∙ z))
          (sym (lead r F.evaluate) ∙ zero))
        where module F = V.On c w v e

      exists : (b : Observation) → Boundary b → Obstruction → Detects → PT.∥ Witness b ∥₁
      exists b bd obs sq = PT.map (λ { (v , e) → v , reads b bd obs sq v e , l , r , e })
        (N.lift m bound (w ∘∙ c))

  abstract
    realizes : Leading → PT.∥ Right ∥₁ → (b : Observation) → Boundary b →
      TwiceZero → Obstruction → Detects → PT.∥ Witness b ∥₁
    realizes lead right b bd twice obs sq = PT.rec PT.squash₁
      (λ { (l , r) → Bracket.exists lead l r b bd obs sq }) (PT.map2 _,_ (E.left twice) right)
