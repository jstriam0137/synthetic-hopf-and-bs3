{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Carriers.FiniteGridCarrierGeometry where

-- One conversion from the finite code table to actual solid carriers.
-- Source, output and both unit observations retain the same product grid.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Properties using (+-comm)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec×)
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridBoundary using (Boundary)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Geometry.GridUnitCarrierData as Units
import Hopf.Geometry.GridUnitPrincipalCarriers as Axes
import Hopf.Geometry.GridUnitAxisClips as Clips
import Hopf.Geometry.GridUnitAxisRank as Rank
import Hopf.Geometry.GridUnitAxisRegions as AxisRegions
import Hopf.Geometry.GridProductBoxAssembly as PairBoxes
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.ProductRegionSections9 as Sections

module Construction (a : AlgebraCase) (algebra : Input.At.Data a) where
  module D = Data.Construction a
    using (dimension; Grid; AmbientInput; AmbientFace; AmbientProper;
      ambient-rank; ambient-weaken; ValidInput)
  module F = Input.At.Structure a algebra
  module G = Axes.Construction a
    using (Axis; AxisBoundary; axis-prop; face-to-unit; moving; fixed)
  module U = Units.Construction a
    using (unit-grid; ambient-wall-box; ambient-wall-here;
      ambient-wall-monotone; valid-wall-inside-boundary)
  module A = Clips.Construction a using (presentation; moving-face)
  module R = Rank.Construction a using (axis-rank-below-nine)
  module AR = AxisRegions.Construction a using (axis-dec)
  module P = PairBoxes.Construction 128 D.dimension D.dimension (127 , refl)
    using (module W; module G; RegionAssembly; presented-assembly)
  module W = P.W
  module B = Sections.Construction 128 D.dimension D.dimension (127 , refl)
    using (RankBound; module Target)
  module C = Core.Construction D.AmbientInput D.AmbientProper
    D.AmbientFace D.ambient-weaken D.ambient-rank using (const9)

  T : D.AmbientInput → D.AmbientInput → Type₀
  T p q = G.Axis left q × Member (F.outputBox p) (snd q)

  propT : (p q : D.AmbientInput) → isProp (T p q)
  propT p q = isProp× (G.axis-prop left q) (member-prop (F.outputBox p) (snd q))

  inside : (q p : D.AmbientInput) → D.AmbientProper q p →
    (r : D.AmbientInput) → T q r → T p r
  inside q p h r member = fst member , F.monotone (fst h) (snd r) (snd member)

  boxRegion : Box 128 D.dimension → W.Region
  W.holds (boxRegion b) q = G.Axis left q × Member b (snd q)
  W.prop (boxRegion b) q = isProp× (G.axis-prop left q) (member-prop b (snd q))
  W.dec (boxRegion b) q = Dec× (AR.axis-dec left q) (member-dec b (snd q))
  W.down (boxRegion b) h member =
    G.face-to-unit (subst (Face _) (fst member) (fst h)) ,
    member-down b (snd h) (snd member)

  carrierRegion : D.AmbientInput → W.Region
  carrierRegion p = boxRegion (F.outputBox p)

  boxPresentation : (b : Box 128 D.dimension) → P.G.ProductBoxPresentation (boxRegion b)
  boxPresentation b = A.presentation left b (boxRegion b)
    (λ q → (λ h → h) , (λ h → h))

  boxAssembly : (b : Box 128 D.dimension) → P.RegionAssembly (boxRegion b)
  boxAssembly b = P.presented-assembly (boxRegion b) (boxPresentation b)

  boxRankBound : (b : Box 128 D.dimension) → B.RankBound (boxRegion b)
  boxRankBound b q member = R.axis-rank-below-nine left q (fst member)

  presentation : (p : D.AmbientInput) → P.G.ProductBoxPresentation (carrierRegion p)
  presentation p = boxPresentation (F.outputBox p)

  assembly : (p : D.AmbientInput) → P.RegionAssembly (carrierRegion p)
  assembly p = boxAssembly (F.outputBox p)

  rankBound : (p : D.AmbientInput) → B.RankBound (carrierRegion p)
  rankBound p = boxRankBound (F.outputBox p)

  image : (p : D.AmbientInput) → D.ValidInput p →
    (q : D.AmbientInput) → T p q → G.AxisBoundary left q
  image p valid q member = fst member , F.boundary p valid (snd q) (snd member)

  module Target (X : Type₀) where
    module S = B.Target X using (solid)
    abstract
      solidBox : (b : Box 128 D.dimension) →
        isEquiv (C.const9 (W.holds (boxRegion b)) {X = X})
      solidBox b = S.solid (boxRegion b) (boxAssembly b) (boxRankBound b)

      solid : (p : D.AmbientInput) → isEquiv (C.const9 (T p) {X = X})
      solid p = solidBox (F.outputBox p)

  -- The common finite unit implication refines to an input-facet box.
  wallCarrier : UnitSide → D.AmbientInput → D.AmbientInput → Type₀
  wallCarrier side p q = G.Axis left q ×
    Member (U.ambient-wall-box (G.moving side p)) (snd q)

  wallRegion : UnitSide → D.AmbientInput → W.Region
  wallRegion side p = boxRegion (U.ambient-wall-box (G.moving side p))

  wallProp : (side : UnitSide) (p q : D.AmbientInput) → isProp (wallCarrier side p q)
  wallProp side p = W.prop (wallRegion side p)

  wallSolid : (X : Type₀) (side : UnitSide) (p : D.AmbientInput) →
    isEquiv (C.const9 (wallCarrier side p) {X = X})
  wallSolid X side p = Target.solidBox X (U.ambient-wall-box (G.moving side p))

  wallInside : (side : UnitSide) (q p : D.AmbientInput) → D.AmbientProper q p →
    (r : D.AmbientInput) → wallCarrier side q r → wallCarrier side p r
  wallInside side q p h r member = fst member ,
    U.ambient-wall-monotone (A.moving-face side (fst h)) (snd r) (snd member)

  unitRefinement : (side : UnitSide) (p : D.AmbientInput) → G.Axis side p →
    (q : D.AmbientInput) → T p q → wallCarrier side p q
  unitRefinement left p axis q member = fst member ,
    F.leftUnit (snd p) (snd q)
      (subst (λ z → Member (F.outputBox z) (snd q))
        (λ i → axis i , snd p) (snd member))
  unitRefinement right p axis q member = fst member ,
    F.rightUnit (fst p) (snd q)
      (subst (λ z → Member (F.outputBox z) (snd q))
        (λ i → fst p , axis i) (snd member))

  wallImage : (side : UnitSide) (p : D.AmbientInput) → G.AxisBoundary side p →
    (q : D.AmbientInput) → wallCarrier side p q → G.AxisBoundary left q
  wallImage side p valid q member = fst member ,
    U.valid-wall-inside-boundary (G.moving side p) (snd valid) (snd q) (snd member)

  selection : UnitSide → D.AmbientInput → D.AmbientInput
  selection left p = p
  selection right p = snd p , fst p

  selectionFace : (side : UnitSide) {p q : D.AmbientInput} → D.AmbientFace p q →
    D.AmbientFace (selection side p) (selection side q)
  selectionFace left h = h
  selectionFace right h = snd h , fst h

  selectionRank : (side : UnitSide) (p : D.AmbientInput) →
    D.ambient-rank (selection side p) ≡ D.ambient-rank p
  selectionRank left p = refl
  selectionRank right p = +-comm (rank (snd p)) (rank (fst p))

  selectionProper : (side : UnitSide) {p q : D.AmbientInput} → D.AmbientProper p q →
    D.AmbientProper (selection side p) (selection side q)
  selectionProper side {p} {q} h = selectionFace side (fst h) ,
    subst2 O._<_ (sym (selectionRank side p)) (sym (selectionRank side q)) (snd h)

  selectionIso : (side : UnitSide) → Iso D.AmbientInput D.AmbientInput
  Iso.fun (selectionIso side) = selection side
  Iso.inv (selectionIso side) = selection side
  Iso.sec (selectionIso left) p = refl
  Iso.sec (selectionIso right) p = refl
  Iso.ret (selectionIso left) p = refl
  Iso.ret (selectionIso right) p = refl

  selected : (side : UnitSide) (p : D.AmbientInput) → G.Axis side p →
    wallCarrier side p (selection side p)
  selected left p axis = axis , U.ambient-wall-here (snd p)
  selected right p axis = axis , U.ambient-wall-here (fst p)
