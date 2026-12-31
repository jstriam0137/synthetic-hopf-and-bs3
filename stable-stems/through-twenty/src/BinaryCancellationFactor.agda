{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryCancellationFactor where

-- For a group of exponent dividing 2n it is enough to test the
-- n-multiple of a class after multiplying the class by an odd number.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open IsGroupHom

module At {G B : Group₀} (c : StemSeven.TorsionTransfer.Comm G) (f : GroupHom B G)
  (n m : ℕ) (u : Inverse 2 m) (bound : (x : fst G) → Period (2 · n) G x)
  (period : (v : fst B) → Period n G (fst f v)) where
  private
    module A = GroupStr (snd G)
    module R = Torsion G c n
  abstract
    cancel : (x : fst G) → isInIm f (pos m ℤ[ G ]· x) → Period n G x
    cancel x t = sym (snd u G (fst R.scale x) (sym (multiply G x 2 n) ∙ bound x))
      ∙ cong (pos (fst u) ℤ[ G ]·_) (sym (homPresℤ· R.scale x (pos m))
         ∙ T.rec (A.is-set _ _) (λ { (v , q) → cong (fst R.scale) (sym q) ∙ period v }) t)
      ∙ rUnitℤ· G (pos (fst u))
