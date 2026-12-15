{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NextTargets where

-- The marked low eighth stem and the Hopf and suspension comparisons
-- used in stems nine and ten.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; rCancelIsEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StableStems.Range using (module Stem)
open import UnstableClient using (hopf; quaternionic; thirteen-seven; fourteen-seven; second-stem; third-stem)
import LowDescent
open import LowClassification public hiding (fourteen-six)
open import SixAxes public using (fourteen-six; first; first-bit; second; james-value; bit; james)
import OctonionicSplitting as Oct
import CriticalEleven

module CriticalTen = CriticalEleven.Ten
module CriticalElevenSphere = CriticalEleven.Square

suspension-four : GroupEquiv A₄ A₅
suspension-four = (fst E₄ , rCancelIsEquiv (fst E₄) (fst (fst twelve-four))
  (snd (fst thirteen-five)) (snd (fst twelve-four))) , snd E₄
  where open LowDescent.Five using (E₄)

-- π₁₂(S³) occurs three times. Knowing it would determine two
-- neighbours as well, including one in the tenth stem.
twelve-two : GroupEquiv (π'Gr 11 (S₊∙ 3)) (π'Gr 11 (S₊∙ 2))
twelve-two = hopf 9

thirteen-four : GroupEquiv (DirProd C₂ (π'Gr 11 (S₊∙ 3))) (π'Gr 12 (S₊∙ 4))
thirteen-four = compGroupEquiv (GroupEquivDirProd thirteen-seven idGroupEquiv) (quaternionic 11)

fourteen-four : GroupEquiv (DirProd (ℤGroup/ 120) (π'Gr 12 (S₊∙ 3))) (π'Gr 13 (S₊∙ 4))
fourteen-four = compGroupEquiv (GroupEquivDirProd fourteen-seven idGroupEquiv) (quaternionic 12)

seventeen-eight : GroupEquiv (DirProd C₂ (π'Gr 15 (S₊∙ 7))) (π'Gr 16 (S₊∙ 8))
seventeen-eight = compGroupEquiv (GroupEquivDirProd (second-stem 11) idGroupEquiv) (Oct.splitting 15)

eighteen-eight : GroupEquiv (DirProd (ℤGroup/ 24) (π'Gr 16 (S₊∙ 7))) (π'Gr 17 (S₊∙ 8))
eighteen-eight = compGroupEquiv (GroupEquivDirProd (third-stem 10) idGroupEquiv) (Oct.splitting 16)

twenty-one-twelve : GroupEquiv (π'Gr 19 (S₊∙ 11)) (π'Gr 20 (S₊∙ 12))
twenty-one-twelve = Stem.step 9 0
