{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17MooreColumn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomRedGr)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
import HopfInvariantOne.Geometry.PositiveWordOnZero as W
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T

module At (f : S₊∙ 74 →∙ S₊∙ 74) where
  private
    module C = Cof.PointedArrow f using (Cofiber)
    module S = Support.At 73 73 f using (vanishes)
    module H = AbGroupStr (coHomRedGr 75 ℤ/2 C.Cofiber .snd)
    squares = CohomologySquares C.Cofiber
  module On (g : T.E.Generators squares) where
    private
      zero1 : T.E.evaluate squares g T.summand1 ≡ H.0g
      zero1 = W.At.on-zero C.Cofiber 68 (4 ∷ 2 ∷ 1 ∷ []) (g (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
        (S.vanishes 66 (<→≢ (6 , refl)) (<→≢ (5 , refl)) (g (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
      zero2 : T.E.evaluate squares g T.summand2 ≡ H.0g
      zero2 = W.At.on-zero C.Cofiber 67 (6 ∷ 2 ∷ []) (g (fsuc (fsuc (fsuc (fsuc fzero)))))
        (S.vanishes 65 (<→≢ (7 , refl)) (<→≢ (6 , refl)) (g (fsuc (fsuc (fsuc (fsuc fzero))))))
      zero3 : T.E.evaluate squares g T.summand3 ≡ H.0g
      zero3 = W.At.on-zero C.Cofiber 66 (6 ∷ 3 ∷ []) (g (fsuc (fsuc (fsuc fzero))))
        (S.vanishes 64 (<→≢ (8 , refl)) (<→≢ (7 , refl)) (g (fsuc (fsuc (fsuc fzero)))))
      zero4 : T.E.evaluate squares g T.summand4 ≡ H.0g
      zero4 = W.At.on-zero C.Cofiber 68 (7 ∷ []) (g (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
        (S.vanishes 66 (<→≢ (6 , refl)) (<→≢ (5 , refl)) (g (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
      zero5 : T.E.evaluate squares g T.summand5 ≡ H.0g
      zero5 = W.At.on-zero C.Cofiber 67 (8 ∷ []) (g (fsuc (fsuc (fsuc (fsuc fzero)))))
        (S.vanishes 65 (<→≢ (7 , refl)) (<→≢ (6 , refl)) (g (fsuc (fsuc (fsuc (fsuc fzero))))))
      zero6 : T.E.evaluate squares g T.summand6 ≡ H.0g
      zero6 = W.At.on-zero C.Cofiber 63 (8 ∷ 3 ∷ 1 ∷ []) (g (fsuc (fsuc fzero)))
        (S.vanishes 61 (<→≢ (11 , refl)) (<→≢ (10 , refl)) (g (fsuc (fsuc fzero))))
      zero7 : T.E.evaluate squares g T.summand7 ≡ H.0g
      zero7 = W.At.on-zero C.Cofiber 63 (8 ∷ 4 ∷ []) (g (fsuc (fsuc fzero)))
        (S.vanishes 61 (<→≢ (11 , refl)) (<→≢ (10 , refl)) (g (fsuc (fsuc fzero))))
      zero8 : T.E.evaluate squares g T.summand8 ≡ H.0g
      zero8 = W.At.on-zero C.Cofiber 66 (9 ∷ []) (g (fsuc (fsuc (fsuc fzero))))
        (S.vanishes 64 (<→≢ (8 , refl)) (<→≢ (7 , refl)) (g (fsuc (fsuc (fsuc fzero)))))
      zero9 : T.E.evaluate squares g T.summand9 ≡ H.0g
      zero9 = W.At.on-zero C.Cofiber 60 (10 ∷ 5 ∷ []) (g fzero)
        (S.vanishes 58 (<→≢ (14 , refl)) (<→≢ (13 , refl)) (g fzero))
      zero10 : T.E.evaluate squares g T.summand10 ≡ H.0g
      zero10 = W.At.on-zero C.Cofiber 63 (12 ∷ []) (g (fsuc (fsuc fzero)))
        (S.vanishes 61 (<→≢ (11 , refl)) (<→≢ (10 , refl)) (g (fsuc (fsuc fzero))))
      zero11 : T.E.evaluate squares g T.summand11 ≡ H.0g
      zero11 = W.At.on-zero C.Cofiber 60 (15 ∷ []) (g fzero)
        (S.vanishes 58 (<→≢ (14 , refl)) (<→≢ (13 , refl)) (g fzero))

      add-zero : {x y : coHomRedGr 75 ℤ/2 C.Cofiber .fst} → x ≡ H.0g → y ≡ H.0g → x H.+ y ≡ H.0g
      add-zero p q = cong₂ H._+_ p q ∙ H.+IdR H.0g

    reduction : T.E.evaluate squares g T.third ≡ SqRed⁺ {A = C.Cofiber} 74 1 (g (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
    reduction = cong (H._+_ (SqRed⁺ {A = C.Cofiber} 74 1 (g (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (add-zero zero1 (add-zero zero2 (add-zero zero3 (add-zero zero4 (add-zero zero5 (add-zero zero6 (add-zero zero7 (add-zero zero8 (add-zero zero9 (add-zero zero10 (add-zero zero11 refl))))))))))) ∙ H.+IdR _
