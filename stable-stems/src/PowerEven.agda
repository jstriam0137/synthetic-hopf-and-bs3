{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerEven where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero; pred-≤-pred)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemSeven.JamesDescent using (module Tiny)
open import SecondStem using (second-stem)
open import StableStems.Vanishing using (fourth-stem)
import StableStems.SixthRange as Sixth
open import PowerAgreement using (Null; dimension)
open import PowerFreeSquare public using (W; Y; L; double)
open import PowerFreeSquare using (Power; module On)

private
  conn : isConnected 12 L
  conn = isConnectedPathSⁿ 11 (ptSn 12) (ptSn 12)

  module Six = GroupStr (snd (π'Gr 17 (S₊∙ 12)))

  abstract
    two : Power 12
    two = Tiny.square (π'Gr 13 (S₊∙ 12)) (group-equiv-bound (second-stem 8) (fin-bound 2))

    four : Power 14
    four x = isContr→isProp (fourth-stem 6) _ _

    six : Power 16
    six x = cong (x Six.·_) (sym (Six.·IdR x)) ∙ Sixth.At.exponent-two 4 x

-- Unbased maps in all three dimensions, including arbitrary values
-- at the two basepoints. Only the upper bound on the sixth stem enters.
abstract
  even : (n : ℕ) → n ≤ 2 → (f : S₊ (suc (dimension n)) → W) → Null (double ∘ f)
  even 0 _ = On.constant 1 (isConnectedSubtr 4 8 conn) two
  even 1 _ = On.constant 3 (isConnectedSubtr 6 6 conn) four
  even 2 _ = On.constant 5 (isConnectedSubtr 8 4 conn) six
  even (suc (suc (suc n))) p = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred p)))
