{-# OPTIONS --safe --cubical --guardedness #-}
module FiveRestriction where

open import Cubical.Foundations.Pointed using (typ)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
import SuspensionRestriction as R

V = typ (Ω (S₊∙ 9))
open R.On (S₊∙ 4) V
  (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) public
