{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelFiberTaggedCup where

-- Pull a tagged fiber-axis cup word back along a map of spaces.
-- Replacement of each selected letter may also transport its degree.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Serre.BorelCupWordValues as Cup
import HopfInvariantOne.Serre.BorelFiniteCoordinates as C
import HopfInvariantOne.Serre.BorelInitialWords as W

module Classes (X : Type₀) where
  module P = Cup.Products X using (H; unit; cup)
  Class = Σ ℕ P.H
  one : Class
  one = 0 , P.unit
  mul : Class → Class → Class
  mul (n , x) (m , y) = n + m , P.cup n m x y
  word : ∀ h (a : F.Fin h → ℕ) → (F.Fin h → Class) → W.Word (C.list h a) → Class
  word zero a v tt = one
  word (suc h) a v ((m , false) , z) = word h (λ i → a (F.suc i)) (λ i → v (F.suc i)) z
  word (suc h) a v ((m , true) , z) = mul (v F.zero) (word h (λ i → a (F.suc i)) (λ i → v (F.suc i)) z)

