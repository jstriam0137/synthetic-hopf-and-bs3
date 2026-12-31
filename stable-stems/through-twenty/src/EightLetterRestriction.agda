{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterRestriction where

-- Vanishing of the degree-eight cohomology group on the target loop space.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedPath; isConnectedSubtr)
import SuspensionRestriction as R
import LoopSphereClasses as L

module Domain = L.At 6 (isConnectedFunSubtr 10 6 _ (isConnectedσ 7 {A = S₊∙ 8} (sphereConnected 8)))
module Target = L.At 14 (isConnectedFunSubtr 18 14 _ (isConnectedσ 15 {A = S₊∙ 16} (sphereConnected 16)))
open Domain public using (encode; one)
open Target public using (V; u; letter)
open R.On (S₊∙ 8) V
  (isConnectedSubtr 3 14 (isConnectedPath 17 (sphereConnected 17) _ _)) public

module On (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to sixteen)
  abstract
    eight : isContr (H 8)
    eight = away 0 7 7 refl
