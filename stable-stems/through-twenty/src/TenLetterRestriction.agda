{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenLetterRestriction where

-- Vanishing of the degree-ten cohomology group on the target loop space.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedPath; isConnectedSubtr)
import SuspensionRestriction as R
import Cubical.Foundations.Pointed
import LoopSphereClasses as L

letters = isConnectedFunSubtr 12 8 _ (isConnectedσ 9 {A = S₊∙ 10} (sphereConnected 10))
high = isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) (Cubical.Foundations.Pointed.pt (S₊∙ 21)) (Cubical.Foundations.Pointed.pt (S₊∙ 21)))
module Domain = L.At 8 letters
module Target = L.At 18 (isConnectedFunSubtr 22 18 _ (isConnectedσ 19 {A = S₊∙ 20} (sphereConnected 20)))
open Domain public using (encode; one)
open Target public using (V; u; letter)
open R.On (S₊∙ 10) V
  (isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) _ _)) public

module On (A : AbGroup ℓ-zero) where
  open Target.On A public using (away; H) renaming (first to twenty)
  abstract
    ten : isContr (H 10)
    ten = away 0 9 9 refl
