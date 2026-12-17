{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableFourth where

-- The quaternionic Hopf summand disappears on stabilization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
open import SuspensionComposition using (iterate)
open import StableEtaBound using (read; module High; Stable)
open import UnstableClient using (quaternionic)
open import EtaTop using (post; E₃)
import SixthVanish
import StableThird
open IsGroupHom

source = π'Gr 14 (S₊∙ 4)
observe = compGroupHom (iterate 14 3 9) High.clean

private
  module A = GroupStr (snd Stable)
  e = fst (quaternionic 13)
  abstract
    factor : (x : fst source) → isInIm read (fst observe x)
    factor x =
      let (v , u) = invEq e x
          z = cong (fst High.clean) (SixthVanish.killed v) ∙ pres1 (snd High.clean)
      in T.∣ u , sym (cong (fst observe) (sym (secEq e x))
        ∙ pres· (snd observe) (fst post v) (fst E₃ u)
        ∙ cong (A._· fst read u) z ∙ A.·IdL _) ∣₁

abstract
  bound : ImageBound 4 (fst observe)
  bound = image-via {m = 4} (fst observe) (fst read) factor StableThird.bound
