{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedPath; isConnectedSubtr)
import SuspensionRestriction as R
import LoopSphereClasses as L

module Domain = L.At 4 (isConnectedFunSubtr 8 4 _ (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6)))
module Target = L.At 10 (isConnectedFunSubtr 14 10 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))
open Domain public using (encode; one)
open Target public using (V; u; letter)
open R.On (S₊∙ 6) V
  (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) public

module On (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to twelve)
  abstract
    six : isContr (H 6)
    six = away 0 5 5 refl
