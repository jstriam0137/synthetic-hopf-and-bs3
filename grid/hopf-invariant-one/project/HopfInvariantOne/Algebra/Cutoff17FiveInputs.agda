{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17FiveInputs where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.Cutoff17JointSyzygy as Joint
import HopfInvariantOne.Algebra.PrimaryAdem as Sq

module At {ℓ} (G : AbGroup ℓ) (act : Sq.SquareAction G)
  (two : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  private module H = AbGroupStr (G .snd)
  module J = Joint.At G act two
  module On (a b c d e : G .fst) where
    raw : ℕ → G .fst
    raw 0 = a
    raw 1 = b
    raw 2 = c
    raw 3 = d
    raw 4 = e
    raw (suc (suc (suc (suc (suc _))))) = H.0g
    private
      z = H.0g
      plus = H._+_
      clear : (x y : G .fst) → y ≡ z → plus x y ≡ x
      clear x y p = cong (plus x) p ∙ H.+IdR x
      z2 : plus z z ≡ z
      z2 = H.+IdL z
      z3 : plus z (plus z z) ≡ z
      z3 = H.+IdL _ ∙ z2
      z4 : plus z (plus z (plus z z)) ≡ z
      z4 = H.+IdL _ ∙ z3
      agrees : (n : ℕ) → J.packed a b c d e n ≡ raw n
      agrees 0 = clear a _ z4
      agrees 1 = H.+IdL _ ∙ clear b _ z3
      agrees 2 = H.+IdL _ ∙ H.+IdL _ ∙ clear c _ z2
      agrees 3 = H.+IdL _ ∙ H.+IdL _ ∙ H.+IdL _ ∙ H.+IdR d
      agrees 4 = H.+IdL _ ∙ H.+IdL _ ∙ H.+IdL _ ∙ H.+IdL e
      agrees (suc (suc (suc (suc (suc n))))) = H.+IdL _ ∙ z4
    zero : J.composite .fst raw ≡ z
    zero = cong (J.composite .fst) (sym (funExt agrees)) ∙ J.vanishes a b c d e
