{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveVanishNine where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
import LoopSphereClasses as L

module Target = L.At 6 (isConnectedFunSubtr 10 6 _ (isConnectedσ 7 {A = S₊∙ 8} (sphereConnected 8)))
open Target public using (u; letter)

module On (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to eight)
  abstract
    four : isContr (H 4)
    four = away 0 3 3 refl

    twelve : isContr (H 12)
    twelve = away 1 3 3 refl
