{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedPath; isConnectedSubtr)
import SuspensionRestriction as R
import LoopSphereClasses as L

module Domain = L.At 3 (isConnectedFunSubtr 7 3 _ (isConnectedσ 4 {A = S₊∙ 5} (sphereConnected 5)))
module Target = L.At 8 (isConnectedFunSubtr 12 8 _ (isConnectedσ 9 {A = S₊∙ 10} (sphereConnected 10)))
open Domain public using (encode; one)
open Target public using (V; u; letter)
open R.On (S₊∙ 5) V
  (isConnectedSubtr 3 8 (isConnectedPath 11 (sphereConnected 11) _ _)) public

module On (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to ten)
  abstract
    five : isContr (H 5)
    five = away 0 4 4 refl

    fifteen : isContr (H 15)
    fifteen = away 1 4 4 refl
