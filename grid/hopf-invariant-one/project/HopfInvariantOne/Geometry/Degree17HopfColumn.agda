{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17HopfColumn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col

eight : Fin 5
eight = fsuc (fsuc (fsuc fzero))

module At (f : S₊∙ 74 →∙ S₊∙ 67) where
  private
    module C = Cof.PointedArrow f using (Cofiber)
    module S = Support.At 73 66 f using (vanishes)
    module H = AbGroupStr (coHomRedGr 75 ℤ/2 C.Cofiber .snd)
    squares = CohomologySquares C.Cofiber
  module On (g : Col.E.Generators squares) where
    private
      kill : ∀ n i → (x : coHomRed n ℤ/2 C.Cofiber) → x ≡ 0ₕ∙ n → SqRed⁺ {A = C.Cofiber} n i x ≡ 0ₕ∙ _
      kill n i x p = cong (SqRed⁺ {A = C.Cofiber} n i) p ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = C.Cofiber} n i .snd)
      zero4 = kill 63 12 (g (fsuc (fsuc fzero))) (S.vanishes 61 (<→≢ (11 , refl)) (<→≢ (3 , refl)) _)
      zero2 = kill 61 14 (g (fsuc fzero)) (S.vanishes 59 (<→≢ (13 , refl)) (<→≢ (5 , refl)) _)
      zero1 = kill 60 15 (g fzero) (S.vanishes 58 (<→≢ (14 , refl)) (<→≢ (6 , refl)) _)
      add-zero : {x y : coHomRed 75 ℤ/2 C.Cofiber} → x ≡ H.0g → y ≡ H.0g → x H.+ y ≡ H.0g
      add-zero p q = cong₂ H._+_ p q ∙ H.+IdR H.0g
    reduction : Col.E.evaluate squares g Col.relation16 ≡ SqRed⁺ {A = C.Cofiber} 67 8 (g eight)
    reduction = cong (H._+_ (SqRed⁺ {A = C.Cofiber} 67 8 (g eight))) (add-zero zero4 (add-zero zero2 (add-zero zero1 refl))) ∙ H.+IdR _
