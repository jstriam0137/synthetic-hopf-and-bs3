{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CutoffSeventeenTowerMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idIsEquiv; isEquiv)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels using (isContr→isProp)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (_∸_; znots)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.FiniteEMComparison as Maps
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Rows
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as End
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
import HopfInvariantOne.Geometry.FiniteAdamsTowerNaturality as Bound
import HopfInvariantOne.Geometry.CutoffSeventeenObservationBounds as Bounds
import HopfInvariantOne.Geometry.ShiftedTowerNaturality as Natural
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as EMNatural

private
  module T = Stages.Window 53 17 (36 , refl) using (Layer; Tower)
  module H = Sphere.Window.At 53 17 (36 , refl) 5 using (first; module I; continuation)
  module B = Bound.Window 53 17 (36 , refl) using (module Layer)
Continuation = T.Tower 5 H.I.S.next
module From (tail : Continuation) (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) where
  private
    module First = T.Layer (tail .fst) using (module S)
    module Second = T.Layer (tail .snd .fst) using (module S)
    module Third = T.Layer (tail .snd .snd .fst) using (module S)
    module Fourth = T.Layer (tail .snd .snd .snd .fst) using (module S)
    module U = Five.At.Stage.R.Chosen 59 r using (module S)
    module V = EM.Stage {X = U.S.next} {L = Rows.coordinates} (s .fst) using (next; projection)
    module W = Six.Window.Selected 53 17 (36 , refl) (H.first , tail) using (actual)
    module P = Real.SixLayerRealization W.actual using (earlyTower)
    module Lift₁ = Lift.StageComparison First.S.projection (r .fst) (idfun∙ H.I.S.next) using (module C; merely-comparison-step)
    module Lift₂ (a : Lift₁.C.LiftData) = Lift.StageComparison Second.S.projection (s .fst) (a .fst) using (module C; merely-comparison-step)
  module With (one : EM.Observations V.next End.coordinates) where
    private
      module Z = EM.Stage {X = V.next} {L = End.coordinates} one using (next; projection)
      end = idfun∙ Z.next
      module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) U.S.projection V.projection Z.projection end using (tower)
      module Lift₃ (a : Lift₁.C.LiftData) (b : Lift₂.C.LiftData a) = Lift.StageComparison Third.S.projection one (b .fst) using (module C; merely-comparison-step)
    Map = Maps.TowerSixMap P.earlyTower F.tower
    private
      build : (a : Lift₁.C.LiftData) (b : Lift₂.C.LiftData a) (c : Lift₃.C.LiftData a b) → Map
      Maps.TowerSixMap.on₀ (build a b c) = idfun∙ _
      Maps.TowerSixMap.on₁ (build a b c) = idfun∙ _
      Maps.TowerSixMap.on₂ (build a b c) = a .fst
      Maps.TowerSixMap.on₃ (build a b c) = b .fst
      Maps.TowerSixMap.on₄ (build a b c) = c .fst
      Maps.TowerSixMap.on₅ (build a b c) = c .fst ∘∙ Fourth.S.projection
      Maps.TowerSixMap.square₀ (build a b c) = ∘∙-idˡ H.I.S.projection ∙ sym (∘∙-idʳ H.I.S.projection)
      Maps.TowerSixMap.square₁ (build a b c) = a .snd
      Maps.TowerSixMap.square₂ (build a b c) = b .snd
      Maps.TowerSixMap.square₃ (build a b c) = c .snd
      Maps.TowerSixMap.square₄ (build a b c) = ∘∙-idʳ (c .fst ∘∙ Fourth.S.projection)
    Chosen = Σ[ a ∈ Lift₁.C.LiftData ] Σ[ b ∈ Lift₂.C.LiftData a ] Lift₃.C.LiftData a b
    realize : Chosen → Map
    realize (a , b , c) = build a b c
    first-map : (u : Chosen) → Maps.TowerSixMap.on₁ (realize u) ≡ idfun∙ H.I.S.next
    first-map _ = refl
    abstract
      choose : PT.∥ Chosen ∥₁
      choose = PT.rec PT.squash₁ (λ a → PT.rec PT.squash₁ (λ b → PT.map (λ c → a , b , c)
        (Lift₃.merely-comparison-step a b (B.Layer.kills (tail .snd .snd .fst) End.coordinates (λ _ → 0 , refl))))
        (Lift₂.merely-comparison-step a (B.Layer.kills (tail .snd .fst) Rows.coordinates Bounds.eight)))
        (Lift₁.merely-comparison-step (B.Layer.kills (tail .fst) (Five.At.L 59) Bounds.five))
      compare : PT.∥ Map ∥₁
      compare = PT.map realize choose
    homogeneous : Natural.HomogeneousLayers F.tower
    homogeneous .Natural.HomogeneousLayers.homogeneous₀ = EMNatural.stage-homogeneous H.I.observations
    homogeneous .Natural.HomogeneousLayers.homogeneous₁ = EMNatural.stage-homogeneous (r .fst)
    homogeneous .Natural.HomogeneousLayers.homogeneous₂ = EMNatural.stage-homogeneous (s .fst)
    homogeneous .Natural.HomogeneousLayers.homogeneous₃ = EMNatural.stage-homogeneous one
    homogeneous .Natural.HomogeneousLayers.homogeneous₄ y i = typ (fiber∙ end) , isContr→isProp (isEquiv.equiv-proof (idIsEquiv (typ Z.next)) (pt Z.next)) (pt (fiber∙ end)) y i
    module On (m : Map) = Natural.Naturality m homogeneous 70 using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
