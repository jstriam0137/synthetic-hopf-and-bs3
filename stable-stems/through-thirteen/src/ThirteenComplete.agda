{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenComplete where

-- The integral thirteenth stem, with the marked product at every
-- stable sphere and in each sufficiently long sphere section.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; bijIso; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import StableStems.Range using (module Stem)
open import ThirteenJames using (Stable; E₉)
import ThirteenDescent as Descent
import NuConeExact as Cone
import ThirteenOnto
open import ThirteenAlphaBeta public using (αβ)
open import ThirteenOnto public using (onto)
open import FibreSeventeen public using (nonzero)
import ThirteenImage
import ThirteenSplitting as Nine
import FourteenCoordinates as Fourteen
import SpectrumCharts as Spectrum

module Base = ThirteenImage.Complete onto nonzero
C₃ = ℤGroup/ 3

module Along {G : Cubical.Algebra.Group.Base.Group₀} (e : GroupEquiv Stable G) where
  chart : GroupEquiv C₃ G
  chart = compGroupEquiv Base.chart e
  marked : fst (fst chart) (1 , tt) ≡ fst (fst e) αβ
  marked = cong (fst (fst e)) Base.marked

stable : (k : ℕ) → GroupEquiv C₃ (Stem.G 13 k)
stable k = Along.chart (Stem.stabilize 13 k)

spectrum : (k : ℕ) → GroupEquiv C₃ (Spectrum.G 13 k)
spectrum k = Along.chart (Spectrum.from-base 13 k)

abstract
  marked : (k : ℕ) → fst (fst (stable k)) (1 , tt) ≡ fst (fst (Stem.stabilize 13 k)) αβ
  marked k = Along.marked (Stem.stabilize 13 k)
  in-spectrum : (k : ℕ) → fst (fst (spectrum k)) (1 , tt) ≡ Spectrum.Products.image 13 k αβ
  in-spectrum k = Along.marked (Spectrum.from-base 13 k)

twenty-two-nine : GroupEquiv (DirProd (ℤGroup/ 2) C₃) (π'Gr 21 (S₊∙ 9))
twenty-two-nine = compGroupEquiv (GroupEquivDirProd idGroupEquiv Base.chart)
  (invGroupEquiv Nine.coordinates)

twenty-three-ten : GroupEquiv (DirProd (ℤGroup/ 2) C₃) (π'Gr 22 (S₊∙ 10))
twenty-three-ten = compGroupEquiv twenty-two-nine
  (BijectionIsoToGroupEquiv (bijIso E₉ Descent.nine-mono Descent.nine))

twenty-seven-fourteen : GroupEquiv (DirProd ℤGroup C₃) (π'Gr 26 (S₊∙ 14))
twenty-seven-fourteen = compGroupEquiv (GroupEquivDirProd idGroupEquiv Base.chart)
  (invGroupEquiv Fourteen.coordinates)

-- Collapsing the bottom cell of Cν induces an equivalence in degree 28.
private
  abstract
    injective : isInjective Cone.top
    injective x t = T.rec (Cubical.Algebra.Group.Base.GroupStr.is-set (snd Cone.Cone) _ _)
      (λ { (v , p) → sym p ∙ ThirteenOnto.vanishes v }) (transport (Cone.kernel x) t)

cone : GroupEquiv Cone.Cone Cone.Nine
cone = BijectionIsoToGroupEquiv (bijIso Cone.top injective Cone.onto)
