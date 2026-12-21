{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaIndependence where

-- An explicit marked subgroup of the stable fourteenth stem modulo
-- doubles, without choosing a representative of the Toda bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SevenSplit using (C₂)
open import KappaOrbit using (G)
open import KappaMark using (κ₂)
open import KappaSeparation using (σ²₂; separate)
import KappaNonzero
import SigmaResidue
import ResiduePlane

private
  abelian = π'-comm 28 {A = S₊∙ 16}
  module Mod = ResiduePlane.For G (Torsion.scale G abelian 2) (λ _ → refl) abelian
  module Pair = Mod.Plane σ²₂ κ₂ SigmaResidue.nonzero KappaNonzero.nonzero separate

residues : Group₀
residues = Mod.group
projection : GroupHom G residues
projection = Mod.projection
inclusion : GroupHom (DirProd C₂ C₂) residues
inclusion = Pair.inclusion

abstract
  injective : isInjective inclusion
  injective = Pair.injective
  first : fst inclusion ((1 , tt) , (0 , tt)) ≡ σ²₂
  first = Pair.first
  second : fst inclusion ((0 , tt) , (1 , tt)) ≡ κ₂
  second = Pair.second
