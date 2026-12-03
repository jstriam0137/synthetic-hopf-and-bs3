{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereFiveFirstLineSurvivor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereFirstPageClass as Page
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SphereFiveCoordinateDetection as Detect
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Bridge
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)

module At (k : ℕ) (j : Fin 5) (n : ℕ) (above : (2 + k) ≤ 5 + n)
  (p : suc (Five.shift j) ≤ (2 + k)) (f : S₊∙ (5 + n) →∙ S₊∙ (2 + k)) (r : Five.At.Stage.R.RealizationData (suc k)) where
  private
    module C = Cof.PointedArrow f using (Cofiber)
    module G = Five.At.Stage.R.Chosen (suc k) r using (module S)
  module B = Page.Sphere k n above f using (A; module I; LiftData; module Tower)

  module In {V W U : Pointed₀} (a : V →∙ G.S.next) (b : W →∙ V) (c : U →∙ W) where
    module T = B.Tower G.S.projection a b c
    NonzeroSurvivor = Σ[ x ∈ T.E.S.Homology .fst ] (¬ (x ≡ T.E.S.Hg.0g)) ×
      (T.E.W.geometric-d₂ .fst x ≡ T.E.T.Hg.0g)

    survivor : Witness C.Cofiber (2 + k) (suc (Five.shift j)) p → PT.∥ B.LiftData ∥₁ → PT.∥ NonzeroSurvivor ∥₁
    survivor w = PT.map (λ v → T.Lifted.class v , T.Lifted.nonzero v no-lift , T.Lifted.survives-d₂ v)
      where
      no-lift : ¬ (Σ[ h ∈ (B.A →∙ G.S.next) ] (B.I.S.projection ∘∙ (G.S.projection ∘∙ h) ≡ f))
      no-lift (h , over) = Detect.At.coordinate-detects k j (4 + n) above f r (G.S.projection ∘∙ h) over
        (w .fst) (Bridge.At.detects C.Cofiber (2 + k) (suc (Five.shift j)) p w)
        (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM ((suc k) + suc (Five.shift j)))
          (funExt λ x i → h .fst x .snd i j)))
