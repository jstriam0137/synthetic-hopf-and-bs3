{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EleventhRestriction where

-- The obstruction in degree 28 need only be tested on a Moore cone.
-- The comparison from sphere tests to cone tests remains an input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares; pullback)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; module Connecting)
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
import HopfInvariantOne.Geometry.PositiveWordOnZero as Zero
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import StemSeven.HighObservationExpressions as W
import StemSeven.EleventhClosure as E

module M = Cof.PointedArrow (Spherical.Initial.twice 25)
private
  module V = Support.At 26 26 (Spherical.Initial.twice 25)
  module H = AbGroupStr (coHomRedGr 28 ℤ/2 M.Cofiber .snd)
  module Y = AbGroupStr (coHomRedGr 28 ℤ/2 (S₊∙ 28) .snd)
  module S = Sphere.Initial 27 using (other-degree)

  on-moore : (g : E.U.Generators (CohomologySquares M.Cofiber))
    → E.U.evaluate (CohomologySquares M.Cofiber) g E.fourth ≡ SqRed⁺ 27 1 (g (fsuc (fsuc fzero)))
  on-moore g = cong (H._+_ _) (cong₂ H._+_ z₁ (H.+IdR _ ∙ z₂) ∙ H.+IdR _) ∙ H.+IdR _
    where
    z₁ = Zero.At.on-zero M.Cofiber 23 (4 ∷ 1 ∷ []) (g (fsuc fzero))
      (V.vanishes 21 (<→≢ (4 , refl)) (<→≢ (3 , refl)) _)
    z₂ = Zero.At.on-zero M.Cofiber 20 (8 ∷ []) (g fzero)
      (V.vanishes 18 (<→≢ (7 , refl)) (<→≢ (6 , refl)) _)

  on-sphere : (g : E.U.Generators (CohomologySquares (S₊∙ 28)))
    → E.U.evaluate (CohomologySquares (S₊∙ 28)) g E.fourth ≡ 0ₕ∙ 28
  on-sphere g = cong₂ Y._+_ z₀ (cong₂ Y._+_ z₁ (Y.+IdR _ ∙ z₂) ∙ Y.+IdR _) ∙ Y.+IdR _
    where
    z₀ = Zero.At.on-zero (S₊∙ 28) 27 (1 ∷ []) (g (fsuc (fsuc fzero)))
      (S.other-degree 26 (<→≢ (0 , refl)) _)
    z₁ = Zero.At.on-zero (S₊∙ 28) 23 (4 ∷ 1 ∷ []) (g (fsuc fzero))
      (S.other-degree 22 (<→≢ (4 , refl)) _)
    z₂ = Zero.At.on-zero (S₊∙ 28) 20 (8 ∷ []) (g fzero)
      (S.other-degree 19 (<→≢ (7 , refl)) _)

module At {A B : Pointed₀} (p : A →∙ B) where
  module C = Cof.PointedArrow p
  module L (d : _) = LES.Sequence p ℤ/2 d using (connecting)
  private
    source = CohomologySquares A
    target = Gr.shift (CohomologySquares C.Cofiber)
    delta : Gr.SquareMap source target
    delta .Gr.SquareMap.component d = L.connecting d
    delta .Gr.SquareMap.commutes d i x = sym (Connecting.Sq-connecting p d i x)

  Comparison : Type₀
  Comparison = (x : coHomRed 28 ℤ/2 A) → L.connecting 28 .fst x ≡ 0ₕ∙ 29 →
    ((f : S₊∙ 28 →∙ A) → coHomFun∙ 28 f x ≡ 0ₕ∙ 28) →
    (m : M.Cofiber →∙ A) → coHomFun∙ 28 m x ≡ 0ₕ∙ 28

  module On (g : W.T.Generators (CohomologySquares C.Cofiber)) (t : E.U.Generators source)
    (witness : (j : Fin 3) → L.connecting (E.degree j) .fst (t j) ≡ E.At.columns C.Cofiber g j) where
    obstruction : coHomRed 28 ℤ/2 A
    obstruction = E.U.evaluate source t E.fourth

    abstract
      closed : L.connecting 28 .fst obstruction ≡ 0ₕ∙ 29
      closed = E.U.map-evaluation delta t E.fourth
        ∙ E.U.generators-evaluation target _ (E.At.columns C.Cofiber g) witness E.fourth
        ∙ E.At.closes C.Cofiber g

      spherical : (f : S₊∙ 28 →∙ A) → coHomFun∙ 28 f obstruction ≡ 0ₕ∙ 28
      spherical f = E.U.map-evaluation (pullback f) t E.fourth
        ∙ on-sphere (λ j → coHomFun∙ (E.degree j) f (t j))

      restrict : Comparison → (m : M.Cofiber →∙ A) →
        SqRed⁺ 27 1 (coHomFun∙ 27 m (t (fsuc (fsuc fzero)))) ≡ 0ₕ∙ 28
      restrict compare m = sym (E.U.map-evaluation (pullback m) t E.fourth
        ∙ on-moore (λ j → coHomFun∙ (E.degree j) m (t j)))
        ∙ compare obstruction closed spherical m
