{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePowerChart where

-- The sole cohomology input is the polynomial basis of ONE preceding
-- Eilenberg–Mac Lane space, through the stated internal cutoff.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomEquiv)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite using (finite-mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Algebra.SquarefreeSlotIndices as Labels
import HopfInvariantOne.Geometry.EMAdmissibleBarFaces as Bar
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as W
import HopfInvariantOne.Geometry.EMSquarefreeRepresentatives as Reps
import HopfInvariantOne.Geometry.FiniteWeightedCupColumns as Column
import HopfInvariantOne.Geometry.FiniteWeightedCupPowers as Power
import HopfInvariantOne.Geometry.FiniteWeightedCupClassBasis as ClassBasis

module At (k D : ℕ) where
  module H = W.At k D using (module Fd; module H; module C; classes)
  module R = Reps.At k D using (generator; normalized)
  module B = Bar.At H.Fd.n using (X; EMs; module P; equivalence)
  l = H.Fd.count
  M = Mask l
  wt : M → ℕ
  wt = weight H.H.weights
  rep : (m : M) → B.X → EM ℤ/2 (wt m)
  rep = λ m → R.generator m .fst
  module C = Column.At B.X M (finite-mask l) wt rep using (Slice; Basis; unit-class; Coeff)
  module P = Power.At B.X M (finite-mask l) wt rep using (module From; module R)
  module L = Labels.At l using (module In)
  module Base = ClassBasis.At.With B.X M (finite-mask l) wt rep (H.C.S.product H.H.weights H.classes) (λ m → R.generator m .snd) R.normalized D
    using (Previous; module From; V; value)
  open Base public using (Previous; V; value)
  module From (prior : Previous) where
    single : C.Basis D
    single = Base.From.single prior
    module All = P.From D single using (chart)
    module Slots (t : ℕ) = L.In H.H.weights t using (module W; coordinates; index)
    on-loops : (s t : ℕ) → AbGroupEquiv (coHomGr t ℤ/2 (B.P.Loops s)) (coHomGr t ℤ/2 (B.EMs s))
    on-loops s t = invGroupEquiv (coHomEquiv t (equivToIso (B.equivalence s)))
    chart : (s t : ℕ) → t ≤ D → AbGroupEquiv (coHomGr t ℤ/2 (B.P.Loops s)) (Slots.W.Coeff t s)
    chart s t le = compGroupEquiv (on-loops s t) (compGroupEquiv (All.chart s t le) (Slots.coordinates t s))
