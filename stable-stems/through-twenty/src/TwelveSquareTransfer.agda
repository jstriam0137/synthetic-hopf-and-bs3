{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwelveSquareTransfer where

-- For q : S¹⁴ → S¹¹ the exchange of S¹⁴ and S¹¹ has positive
-- sign. Leave the two output factors reversed, since the exchange
-- of two copies of S¹¹ would have negative sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import Cubical.HITs.Susp using (suspFun∙; suspFunComp)
open import SuspensionSmash using (module On; even-swap)
import SuspendedWhiteheadSquare

module For (q : S₊∙ 14 →∙ S₊∙ 11) where
  open SuspendedWhiteheadSquare.At q public using (module A; module B; Null)
  module H = On q
  w : S₊∙ 28 →∙ S₊∙ 22
  w = H.rise 10 ∘∙ H.rise 13
  left = suspFun∙ (fst (H.rise 10))
  right = suspFun∙ (fst (H.rise 13))

  abstract
    evaluate : (u v : S₊ 14) → fst w (u ⌣S v) ≡ fst q v ⌣S fst q u
    evaluate u v = cong (fst (H.rise 10))
      (H.natural 13 u v ∙ even-swap 14 11 77 refl refl u (fst q v))
      ∙ H.natural 10 (fst q v) u

    square : Null → B.W ∘∙ (left ∘∙ right) ≡ const∙ (S₊∙ 29) (S₊∙ 12)
    square z = cong (B.W ∘∙_) (sym (ΣPathP
        (suspFunComp (fst (H.rise 10)) (fst (H.rise 13)) , rUnit refl)))
      ∙ SuspendedWhiteheadSquare.At.reversed q z w evaluate
