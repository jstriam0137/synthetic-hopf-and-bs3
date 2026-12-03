{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayFirstLinePower where

-- In exact internal degree 2^m, the genuine first May page in
-- cohomological degree one consists of a single F₂ at May weight one.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.EdgeFirstLineIndices as Indices
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Support
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayWeightZero as Zero

module Construction (m : ℕ) where
  private
    d = CF.twoPower m
    E₁ = May.InDegree.Associated.FirstPagePositive d
    index = Indices.Power.survivor m
    one = Support.Construction.Point.equiv (Tri.Construction.Index d 0 0) AC.Scalars (Indices.Power.contractible m)
  survives : AbGroupEquiv AC.Scalars (E₁ 1 0)
  survives = compGroupEquiv one (Tri.Construction.equivalence d 0 0)
  generator : survives .fst .fst true ≡ Tri.Construction.equivalence d 0 0 .fst .fst (Tri.Construction.Basis.basis d 0 0 index .fst true)
  generator = refl
  below : isContr (E₁ 0 0 .fst)
  below = Zero.InDegree.first-page-zero d 0
  above : (p : ℕ) → isContr (E₁ (suc (suc p)) 0 .fst)
  above p = isOfHLevelRespectEquiv 0 (Tri.Construction.equivalence d (suc p) 0 .fst)
    (Support.Construction.empty-support (Tri.Construction.Index d (suc p) 0) AC.Scalars (Indices.Power.empty-above m p))
