{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeTargetSpan where

-- The only possible cohomology relations in the high test fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsTerms using (H; module At)
open IsGroupHom

open import TowerProbeEquations using (target)
open import ProbeTargetCover using (g; t)
open import ProbeTargetWords using (s₅; s₈; s₆₂; s₉; s₆₃; s₇₂)
open import BinarySubspace using (Subspace; has)
import ProbeTargetWords as Tgt
import SingleEMBasis
import StableReduction as R

abstract
  span60 : (P : Subspace (H target 60)) →
    has P s₅ →
    (x : fst (H target 60)) → has P x
  span60 P = Tgt.Test60.conclude P (R.At.generates 53 60 (47 , refl) (47 , refl))
    (SingleEMBasis.Window.generate 54 5 (49 , refl))

  span63 : (P : Subspace (H target 63)) →
    has P s₆₂ → has P s₈ →
    (x : fst (H target 63)) → has P x
  span63 P = Tgt.Test63.conclude P (R.At.generates 53 63 (44 , refl) (44 , refl))
    (SingleEMBasis.Window.generate 54 8 (46 , refl))

  span64 : (P : Subspace (H target 64)) →
    has P s₆₃ → has P s₇₂ → has P s₉ → has P ∣ g ∣₂ → has P ∣ t ∣₂ →
    (x : fst (H target 64)) → has P x
  span64 P = Tgt.Test64.conclude P (R.At.generates 53 64 (43 , refl) (43 , refl))
    (SingleEMBasis.Window.generate 54 9 (45 , refl)) (SingleEMBasis.Window.generate 63 0 (63 , refl))
