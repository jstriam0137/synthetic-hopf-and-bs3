{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.DoubleWallSections17 where

-- Two independent wall descents give a product mapping-space chart.
-- Reassociation of clipped predicates is carried by explicit maps in both
-- directions and ordinary propositional inverse laws.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Geometry.WallSuspensionModel
open import Hopf.Cochains.SuspensionDescent using (constantFunction)
import Hopf.Geometry.WallSections17 as Sections
import Hopf.Geometry.WallChartBoundaries17 as OpaqueCharts
import Hopf.Cochains.BoundedRegionEquivalence as RegionEquivalence
import Hopf.Cochains.ConstantRestrictionEquiv17 as ConstantEquivalences
import Hopf.Cochains.CoefficientExtensionSpaceConstruction17 as RoomConstructor
import Hopf.Foundations.EquivalenceTransport as EquivalenceTransport

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module S = Sections.Construction Cell proper inclusive weaken reflexive rank
  module C = S.C
  module W = S.W
  module Boundaries = OpaqueCharts.Construction Cell proper inclusive weaken reflexive rank
    using (module Coefficients)
  module Constants = ConstantEquivalences.Construction Cell proper inclusive weaken rank
    using (coefficient; restriction)
  open W

  module Target (X : Type ℓ) where

    module T = S.Target X
    module Base = T.Coefficients full X (C.const17 (holds full))
      using (CoefficientRoom; wallReference; wallModel)
    module MakeBase = RoomConstructor.Construction.Coefficients
      Cell proper inclusive weaken reflexive rank X full X (C.const17 (holds full))
      using (make)
    module BaseBoundary = Boundaries.Coefficients X full X (C.const17 (holds full))
      using (model; modelReadback)

    Solid : Region → Type ℓ
    Solid b = isEquiv (C.const17 (holds b) {X = X})

    toFull : (b : Region) → Inclusion b full
    toFull b p u = tt*

    abstract
      coefficientFromSolid : (b : Region) → Solid b → Base.CoefficientRoom b
      coefficientFromSolid b good = MakeBase.make b (toFull b)
        (Constants.coefficient X (holds b) (holds full) (toFull b) good)

      solidRestriction : (lo hi : Region) (j : Inclusion lo hi)
        → Solid lo → Solid hi → isEquiv (C.res17 j {X = X})
      solidRestriction lo hi j low high =
        Constants.restriction X (holds lo) (holds hi) j low high

    module Double (fs gs : List FacetPair)
      (allSolid : AllClips (AllClips Solid gs) fs full) where

      rightRoom finalRoom : Region
      rightRoom = walls gs full
      finalRoom = walls fs rightRoom

      rightSolid : AllClips Solid gs full
      rightSolid = all-clips-here {Q = AllClips Solid gs} {fs = fs} {b = full} allSolid

      rightReady : AllClips Base.CoefficientRoom gs full
      rightReady = map-all-clips {Q = Solid} {R = Base.CoefficientRoom}
        coefficientFromSolid {fs = gs} {b = full} rightSolid

      rightModel = BaseBoundary.model gs full (λ p u → u)
        rightReady

      P : Type ℓ
      P = WallSphere (length gs) → X

      rho : P → T.Sec rightRoom
      rho = equivFun (chart rightModel)

      module Coeff = T.Coefficients rightRoom P rho
        using (CoefficientRoom; coefficientAt; wallReference; wallModel)
      module CoeffBoundary = Boundaries.Coefficients X rightRoom P rho
        using (model; modelReadback)
      module MakeCoeff = RoomConstructor.Construction.Coefficients
        Cell proper inclusive weaken reflexive rank X rightRoom P rho
        using (make)

      rightModelReadback = BaseBoundary.modelReadback gs full (λ p u → u)
        rightReady

      presentedCoefficient : (b c : Region)
        (into : Inclusion c (walls gs b)) (out : Inclusion (walls gs b) c)
        → AllClips Solid gs b → Coeff.CoefficientRoom c
      presentedCoefficient b c into out localSolid = MakeCoeff.make c combined good
        where
        under : Inclusion (walls gs b) rightRoom
        under p u = tt* , snd u
        combined : Inclusion c rightRoom
        combined p u = under p (into p u)
        regionEquiv : C.Cochain17 (holds (walls gs b)) X ≃ C.Cochain17 (holds c) X
        regionEquiv = RegionEquivalence.Construction.Regions.restrictionEquiv17
          Cell proper inclusive weaken rank (holds c) (holds (walls gs b))
          (prop c) (prop (walls gs b)) into out X

        underGood : isEquiv
          (C.res17 {U = holds (walls gs b)} {V = holds rightRoom} under {X = X})
        underGood = T.wallComparison gs b full (toFull b)
          (T.comparisonsFromClips gs Solid Solid solidRestriction
            b full (toFull b) localSolid rightSolid)

        good : isEquiv (C.res17 {U = holds c} {V = holds rightRoom} combined {X = X} ∘ rho)
        good = EquivalenceTransport.alongMap
          {A = P} {B = C.Cochain17 (holds c) X}
          {f = C.res17 {U = holds c} {V = holds (walls gs b)} into {X = X}
            ∘ C.res17 {U = holds (walls gs b)} {V = holds rightRoom} under {X = X} ∘ rho}
          {g = C.res17 {U = holds c} {V = holds rightRoom} combined {X = X} ∘ rho}
          (λ p → C.res-compose17 {X = X} {U = holds c} {V = holds (walls gs b)}
            {W = holds rightRoom} into under (rho p))
          (snd (compEquiv {A = P} {B = C.Cochain17 (holds rightRoom) X}
            {C = C.Cochain17 (holds c) X} (chart rightModel)
            (compEquiv {A = C.Cochain17 (holds rightRoom) X}
              {B = C.Cochain17 (holds (walls gs b)) X}
              {C = C.Cochain17 (holds c) X}
              (C.res17 {U = holds (walls gs b)} {V = holds rightRoom} under {X = X} , underGood)
              regionEquiv)))

      liftClips : (hs : List FacetPair) (b c : Region)
        (into : Inclusion c (walls gs b)) (out : Inclusion (walls gs b) c)
        → AllClips (AllClips Solid gs) hs b
        → AllClips Coeff.CoefficientRoom hs c
      liftClips [] b c into out (clips-empty good) =
        clips-empty (presentedCoefficient b c into out good)
      liftClips (h ∷ hs) b c into out (clips-step hb hp hn) = clips-step
        (liftClips hs b c into out hb)
        (liftClips hs (clip b (positive h)) (clip c (positive h))
          (intoClip (positive h)) (outClip (positive h)) hp)
        (liftClips hs (clip b (negative h)) (clip c (negative h))
          (intoClip (negative h)) (outClip (negative h)) hn)
        where
        intoClip : (d : Region) → Inclusion (clip c d) (walls gs (clip b d))
        intoClip d p u = (fst (into p (fst u)) , snd u) , snd (into p (fst u))
        outClip : (d : Region) → Inclusion (walls gs (clip b d)) (clip c d)
        outClip d p u = out p (fst (fst u) , snd u) , snd (fst u)

      outerModel = CoeffBoundary.model fs rightRoom (λ p u → u)
        (liftClips fs full rightRoom (λ p u → u) (λ p u → u) allSolid)

      outerModelReadback = CoeffBoundary.modelReadback fs rightRoom (λ p u → u)
        (liftClips fs full rightRoom (λ p u → u) (λ p u → u) allSolid)

      doubleChart : (WallSphere (length fs) × WallSphere (length gs) → X)
        ≃ T.Sec finalRoom
      doubleChart = productChart (Coeff.wallReference fs rightRoom (λ p u → u)) outerModel
