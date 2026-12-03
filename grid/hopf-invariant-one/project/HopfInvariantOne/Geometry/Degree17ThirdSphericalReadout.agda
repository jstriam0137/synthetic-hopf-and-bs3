{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdSphericalReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRedGr; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares; pullback)
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.PositiveWordOnZero as W
import HopfInvariantOne.Geometry.SphereInitialEMStage as S

private
  sphere = S₊∙ 75
  module G = AbGroupStr (coHomRedGr 75 ℤ/2 sphere .snd)

module On (g : T.E.Generators (CohomologySquares sphere)) where
  private
    z0 : T.E.evaluate (CohomologySquares sphere) g T.summand0 ≡ G.0g
    z0 = W.At.on-zero sphere 74 (1 ∷ []) (g (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (S.Initial.other-degree 74 73 (<→≢ (0 , refl)) _)
    z1 : T.E.evaluate (CohomologySquares sphere) g T.summand1 ≡ G.0g
    z1 = W.At.on-zero sphere 68 (4 ∷ 2 ∷ 1 ∷ []) (g (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (S.Initial.other-degree 74 67 (<→≢ (6 , refl)) _)
    z2 : T.E.evaluate (CohomologySquares sphere) g T.summand2 ≡ G.0g
    z2 = W.At.on-zero sphere 67 (6 ∷ 2 ∷ []) (g (fsuc (fsuc (fsuc (fsuc fzero))))) (S.Initial.other-degree 74 66 (<→≢ (7 , refl)) _)
    z3 : T.E.evaluate (CohomologySquares sphere) g T.summand3 ≡ G.0g
    z3 = W.At.on-zero sphere 66 (6 ∷ 3 ∷ []) (g (fsuc (fsuc (fsuc fzero)))) (S.Initial.other-degree 74 65 (<→≢ (8 , refl)) _)
    z4 : T.E.evaluate (CohomologySquares sphere) g T.summand4 ≡ G.0g
    z4 = W.At.on-zero sphere 68 (7 ∷ []) (g (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (S.Initial.other-degree 74 67 (<→≢ (6 , refl)) _)
    z5 : T.E.evaluate (CohomologySquares sphere) g T.summand5 ≡ G.0g
    z5 = W.At.on-zero sphere 67 (8 ∷ []) (g (fsuc (fsuc (fsuc (fsuc fzero))))) (S.Initial.other-degree 74 66 (<→≢ (7 , refl)) _)
    z6 : T.E.evaluate (CohomologySquares sphere) g T.summand6 ≡ G.0g
    z6 = W.At.on-zero sphere 63 (8 ∷ 3 ∷ 1 ∷ []) (g (fsuc (fsuc fzero))) (S.Initial.other-degree 74 62 (<→≢ (11 , refl)) _)
    z7 : T.E.evaluate (CohomologySquares sphere) g T.summand7 ≡ G.0g
    z7 = W.At.on-zero sphere 63 (8 ∷ 4 ∷ []) (g (fsuc (fsuc fzero))) (S.Initial.other-degree 74 62 (<→≢ (11 , refl)) _)
    z8 : T.E.evaluate (CohomologySquares sphere) g T.summand8 ≡ G.0g
    z8 = W.At.on-zero sphere 66 (9 ∷ []) (g (fsuc (fsuc (fsuc fzero)))) (S.Initial.other-degree 74 65 (<→≢ (8 , refl)) _)
    z9 : T.E.evaluate (CohomologySquares sphere) g T.summand9 ≡ G.0g
    z9 = W.At.on-zero sphere 60 (10 ∷ 5 ∷ []) (g fzero) (S.Initial.other-degree 74 59 (<→≢ (14 , refl)) _)
    z10 : T.E.evaluate (CohomologySquares sphere) g T.summand10 ≡ G.0g
    z10 = W.At.on-zero sphere 63 (12 ∷ []) (g (fsuc (fsuc fzero))) (S.Initial.other-degree 74 62 (<→≢ (11 , refl)) _)
    z11 : T.E.evaluate (CohomologySquares sphere) g T.summand11 ≡ G.0g
    z11 = W.At.on-zero sphere 60 (15 ∷ []) (g fzero) (S.Initial.other-degree 74 59 (<→≢ (14 , refl)) _)

    add-zero : {x y : coHomRedGr 75 ℤ/2 sphere .fst} → x ≡ G.0g → y ≡ G.0g → x G.+ y ≡ G.0g
    add-zero p q = cong₂ G._+_ p q ∙ G.+IdR G.0g
  abstract
    zero : T.E.evaluate (CohomologySquares sphere) g T.third ≡ G.0g
    zero = (add-zero z0 (add-zero z1 (add-zero z2 (add-zero z3 (add-zero z4 (add-zero z5 (add-zero z6 (add-zero z7 (add-zero z8 (add-zero z9 (add-zero z10 (add-zero z11 refl))))))))))))

abstract
  vanishes : {X : Pointed₀} (g : T.E.Generators (CohomologySquares X)) (f : S₊∙ 75 →∙ X)
    → coHomFun∙ 75 f (T.E.evaluate (CohomologySquares X) g T.third) ≡ 0ₕ∙ 75
  vanishes g f = T.E.map-evaluation (pullback f) g T.third ∙ On.zero _
