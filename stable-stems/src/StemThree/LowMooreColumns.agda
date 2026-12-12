{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.LowMooreColumns where

-- On the actual degree-two cone in dimension 23, every lower-degree
-- summand disappears. Both displayed tower differentials reduce to Sq¹
-- of their top coordinate. This is a geometric two-cell computation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
import HopfInvariantOne.Geometry.PositiveWordOnZero as Zero
import StemThree.LowObservationExpressions as W

module C = Cof.PointedArrow (Spherical.Initial.twice 21)
private
  module V = Support.At 22 22 (Spherical.Initial.twice 21)
  module H = AbGroupStr (coHomRedGr 24 ℤ/2 C.Cofiber .snd)
  squares = CohomologySquares C.Cofiber
  add-zero : {x y : coHomRedGr 24 ℤ/2 C.Cofiber .fst}
    → x ≡ H.0g → y ≡ H.0g → x H.+ y ≡ H.0g
  add-zero p q = cong₂ H._+_ p q ∙ H.+IdR H.0g

first : (g : W.E.Generators squares)
  → W.E.evaluate squares g W.r5 ≡ SqRed⁺ 23 1 (g (fsuc (fsuc fzero)))
first g = cong (H._+_ _) (add-zero z21 (add-zero z20 refl)) ∙ H.+IdR _
  where
  z21 : SqRed⁺ 22 2 (SqRed⁺ 21 1 (g (fsuc fzero))) ≡ H.0g
  z21 = Zero.At.on-zero C.Cofiber 21 (2 ∷ 1 ∷ []) (g (fsuc fzero))
    (V.vanishes 19 (<→≢ (2 , refl)) (<→≢ (1 , refl)) _)
  z20 : SqRed⁺ 20 4 (g fzero) ≡ H.0g
  z20 = Zero.At.on-zero C.Cofiber 20 (4 ∷ []) (g fzero)
    (V.vanishes 18 (<→≢ (3 , refl)) (<→≢ (2 , refl)) _)

second : (g : W.T.Generators squares)
  → W.T.evaluate squares g W.third ≡ SqRed⁺ 23 1 (g (fsuc (fsuc fzero)))
second g = cong (H._+_ _) (add-zero z22 (add-zero z20 refl)) ∙ H.+IdR _
  where
  z22 : SqRed⁺ 22 2 (g (fsuc fzero)) ≡ H.0g
  z22 = Zero.At.on-zero C.Cofiber 22 (2 ∷ []) (g (fsuc fzero))
    (V.vanishes 20 (<→≢ (1 , refl)) (<→≢ (0 , refl)) _)
  z20 : SqRed⁺ 20 4 (g fzero) ≡ H.0g
  z20 = Zero.At.on-zero C.Cofiber 20 (4 ∷ []) (g fzero)
    (V.vanishes 18 (<→≢ (3 , refl)) (<→≢ (2 , refl)) _)
