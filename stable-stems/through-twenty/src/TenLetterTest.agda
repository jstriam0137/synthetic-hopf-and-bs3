{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TenLetterTest where

-- Specialize detection on words to the alphabet S¹⁰.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import TenLetterRestriction using (encode)
import JamesWordClasses
import JamesWordDetection
open JamesWordClasses.At 8 using (Words)

connected : isConnected 2 Words
connected = subst (isConnected 2) (isoToPath (equivToIso encode))
  (isConnectedSubtr 2 9 (isConnectedPath 11 (sphereConnected 11) _ _))

open JamesWordDetection.At.Connected 8 connected public using (two; three)
