{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Octahedral.ChamberMarks where

-- Four markings of the same actual frame geometry.  Their charts are pulled
-- from one common choice, so every degree formula concerns the literal
-- forgetful map of the original geometric square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetUnit)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.OrientedTopClass as OT
import SyntheticGeometry.Cellular.MarkedCellClasses as MC
import SyntheticGeometry.Cellular.ChamberMarkSquare as CMS
import SyntheticGeometry.Cellular.DescendingTopClass as Descent
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.GlobalChambers as Global
import SyntheticGeometry.Octahedral.ChamberCoverCounts as Count
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.FrameOrientation as Orientation
import SyntheticGeometry.BS3.Octahedral.ChamberSigns as Sign
import SyntheticGeometry.BS3.Octahedral.FrameDimension as Dimension
import SyntheticGeometry.BS3.Octahedral.MarkedDimension as MarkedDimension
import SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits as FiniteFaces
import SyntheticGeometry.BS3.Octahedral.FiniteEdgeOrbits as FiniteEdges
import SyntheticGeometry.BS3.LowerGeometry.MarkedConnectivity as Connected
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates
  using (Presentation; Triangles; frame-equiv)

module Common = OT.Family C.Base Presentation Dimension.Direction Orientation.direction-orientation
  using (Charts; choose)

charts-exist : PT.∥ Common.Charts ∥₁
charts-exist = Common.choose FiniteFaces.finite-chamber-orbits FiniteEdges.finite-edge-orbits

chamber : Triangles C.origin
chamber = frame-equiv .fst N.T-t00001

axis-root : Count.Faces C.Axes
axis-root = (C.origin , Connected.axis) , chamber
diagonal-root : Count.Faces O.Diagonals
diagonal-root = (C.origin , Connected.diagonal) , chamber
flag-root : Count.Faces Count.Both
flag-root = Connected.flag-origin , chamber
blank-root : Count.Faces Count.Blank
blank-root = (C.origin , tt) , chamber

blank-connected : isConnected 2 (Σ C.Base Count.Blank)
blank-connected = isConnectedRetractFromIso 2
  (iso fst (λ t → t , tt) (λ _ → refl) (λ { (_ , tt) → refl })) C.base-connected

module WithCharts (ℓX : Level) (charts : Common.Charts) where
  module Model (M : C.Base → Type₀) = MC.Family.Model ℓX C.Base Presentation
    Dimension.Direction Sign.positive Orientation.direction-orientation charts M using (Mark)

  mark : (M : C.Base → Type₀) (finite : (T : C.Base) → isFinSet (M T))
    → isConnected 2 (Σ C.Base M) → Count.Faces M → Model.Mark M
  mark M finite connected root = record
    { root = root
    ; finite-regions = Cells.regions-finite
    ; finite-edges = Cells.edges-finite
    ; connected-base = connected
    ; dim-v = Cells.dim-v
    ; dim-e = Cells.dim-e
    ; dim-f = Cells.dim-f }
    where
    module Cells = Dimension.FiniteMarks M finite
      using (regions-finite; edges-finite; dim-v; dim-e; dim-f)

  axes : Model.Mark C.Axes
  axes = mark C.Axes MarkedDimension.axes-finite Connected.axis-base-connected axis-root
  diagonals : Model.Mark O.Diagonals
  diagonals = mark O.Diagonals MarkedDimension.diagonals-finite Connected.diagonal-base-connected diagonal-root
  flags : Model.Mark Count.Both
  flags = mark Count.Both MarkedDimension.marks-finite Connected.flag-base-connected flag-root
  blank : Model.Mark Count.Blank
  blank = mark Count.Blank (λ _ → isFinSetUnit) blank-connected blank-root

  module Square = CMS.Family.Square ℓX ℓ-zero C.Base Presentation Dimension.Direction
    Sign.positive Orientation.direction-orientation charts Global.local-connected Global.all-edges
    C.Axes O.Diagonals Count.Blank (λ _ → tt) axes diagonals flags blank
    using (module Counts; module At)
  module Exact = Square.Counts (Count.axis-four axis-root) (Count.diagonal-three diagonal-root)
    (Count.from-axis-three blank-root) (Count.from-diagonal-four blank-root)
    using (module Joint; module Loop)

  abstract
    joint : (X : Pointed ℓX) → isConnected 4 (typ X) → isConnected 3 (typ (Ω X))
      → (g : F.Frames → typ X)
      → Path (F.Marks.Axial → typ X) (λ x → g (fst x)) (λ _ → pt X)
      → Path (F.Marks.DiagonalFrames → typ X) (λ x → g (fst x)) (λ _ → pt X)
      → PT.∥ g ≡ (λ _ → pt X) ∥₁
    joint X cx cl = Result.joint
      where module Result = Exact.Joint X cx cl using (joint)

  module Loops (Z : Pointed ℓX) (cx : isConnected 4 (typ (Ω Z)))
    (cl : isConnected 3 (typ (Ω (Ω Z)))) where
    module Raw = Exact.Loop Z cx cl using (extend; difference)
    module Matching = Descent.Descent.Matching F.Marks.flag-axis F.Marks.flag-diagonal
      fst fst (λ _ → refl) Z using (projection)
    projection-agrees : Matching.projection ≡ F.Marks.forget-marks
    projection-agrees = funExt λ
      { (P.inl (w , a)) → refl
      ; (P.inr (w , d)) → refl
      ; (P.push (w , a , d) i) → refl }
    abstract
      difference : (k : F.Marks.Flags → typ (Ω Z))
        → PT.∥ Σ[ f ∈ (F.Marks.Axial → typ (Ω Z)) ] Σ[ g ∈ (F.Marks.DiagonalFrames → typ (Ω Z)) ]
          ((x : F.Marks.Flags) → k x ≡ sym (f (F.Marks.flag-axis x)) ∙ g (F.Marks.flag-diagonal x)) ∥₁
      difference = Raw.difference
      extend : ((k : F.Marks.Flags → typ (Ω (Ω Z)))
        → PT.∥ Σ[ h ∈ (F.Marks.DiagonalFrames → typ (Ω (Ω Z))) ]
          ((j : F.Marks.Flags) → h (F.Marks.flag-diagonal j) ≡ k j) ∥₁)
        → (k : F.Marks.OrbitOverlap → typ (Ω Z))
        → PT.∥ Σ[ h ∈ (F.Frames → typ (Ω Z)) ] k ≡ (λ x → h (F.Marks.forget-marks x)) ∥₁
      extend extension k = PT.map (λ { (h , p) → h , p ∙ funExt λ x → cong h (funExt⁻ projection-agrees x) })
        (Raw.extend extension k)
