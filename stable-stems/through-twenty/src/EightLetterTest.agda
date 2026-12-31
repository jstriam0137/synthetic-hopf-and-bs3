{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EightLetterTest where

-- Specialize detection on words to the alphabet S⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import EightLetterRestriction using (encode)
import JamesWordClasses
import JamesWordDetection
open JamesWordClasses.At 6 using (Words)

connected : isConnected 2 Words
connected = subst (isConnected 2) (isoToPath (equivToIso encode))
  (isConnectedSubtr 2 7 (isConnectedPath 9 (sphereConnected 9) _ _))

open JamesWordDetection.At.Connected 6 connected public using (two; three)
