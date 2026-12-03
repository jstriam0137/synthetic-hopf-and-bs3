{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17DetectedTarget where

-- An injective mod-two middle-coordinate and zero incoming differential
-- give a faithful geometric-to-cobar target map, computed on cycles.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso; retEq)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; GroupEquiv→GroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Coord
import HopfInvariantOne.Algebra.OneDimensionalDetection as One
import HopfInvariantOne.Algebra.Cutoff17ThirdLine as Line
import HopfInvariantOne.Algebra.Cutoff17TargetUnique as Unique
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops

module At (C : HC.ShortComplex ℓ-zero) (read : AbGroupHom (HC.ShortComplex.Middle C) ℤ/2)
  (faithful : (x y : HC.ShortComplex.Middle C .fst) → read .fst x ≡ read .fst y → x ≡ y)
  (zero : (x : HC.ShortComplex.Incoming C .fst) → HC.ShortComplex.incoming C .fst x ≡ AbGroupStr.0g (HC.ShortComplex.Middle C .snd)) where
  private
    module H = HC.Construction C
    module N = One.NoBoundaries C zero
    module Q = Coord.At C read faithful zero
    module O = Ops.At 0
    line = compGroupEquiv Coord.binary Line.equivalence
  coordinate : AbGroupHom H.Homology ℤ/2
  coordinate = Q.coordinate
  target-map : AbGroupHom H.Homology O.Target
  target-map = compGroupHom coordinate (GroupEquiv→GroupHom line)
  abstract
    on-cycle : (z : H.Cycles .fst) → coordinate .fst (H.class z) ≡ read .fst (z .fst)
    on-cycle z = cong (λ (w : H.Cycles .fst) → read .fst (w .fst)) (retEq (N.equivalence .fst) z)
    reflects : (x : H.Homology .fst) → target-map .fst x ≡ AbGroupStr.0g (O.Target .snd) → x ≡ H.Hg.0g
    reflects x p = Q.faithful x H.Hg.0g (isoFunInjective (equivToIso (line .fst)) _ _
      (p ∙ sym (IsGroupHom.pres1 (target-map .snd))))
    to-named : (x : H.Homology .fst) → ¬ (x ≡ H.Hg.0g) → target-map .fst x ≡ O.expected
    to-named x nz = Unique.nonzero-is-expected (target-map .fst x) (λ p → nz (reflects x p))
    on-one : (z : H.Cycles .fst) → read .fst (z .fst) ≡ fone → target-map .fst (H.class z) ≡ O.expected
    on-one z hit = cong (line .fst .fst) (on-cycle z ∙ hit) ∙ Line.generator
    class-nonzero : (z : H.Cycles .fst) → ¬ (z .fst ≡ H.Mg.0g) → ¬ (H.class z ≡ H.Hg.0g)
    class-nonzero z nz e = PT.rec isProp⊥ (λ { (u , p) → nz (cong fst (sym p) ∙ zero u) }) (H.class-zero→image z e)
