{-# OPTIONS --safe --cubical --guardedness #-}
module SphericalDimensionClient where

open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import HopfInvariantOne.Continuation.SphericalHopfInvariantOne using (classification)
open import HopfInvariantOne.Continuation.SphericalDimensionReadback using (Listed; read)

sphere-dimension : (n : ℕ) → HSpace (S₊∙ n) → Listed n
sphere-dimension n multiplication = read n (classification n multiplication)
