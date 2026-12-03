{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16SecondSphericalRead where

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
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as T
import HopfInvariantOne.Geometry.PositiveWordOnZero as W
import HopfInvariantOne.Geometry.SphereInitialEMStage as S

private
  sphere = S₊∙ 75
  module G = AbGroupStr (coHomRedGr 75 ℤ/2 sphere .snd)

module On (g : T.E.Generators (CohomologySquares sphere)) where
  private
    z0 : T.E.evaluate (CohomologySquares sphere) g (T.E.square 8 (T.E.generator (fsuc (fsuc (fsuc fzero))))) ≡ G.0g
    z0 = W.At.on-zero sphere 67 (8 ∷ []) (g (fsuc (fsuc (fsuc fzero)))) (S.Initial.other-degree 74 66 (<→≢ (7 , refl)) _)
    z1 : T.E.evaluate (CohomologySquares sphere) g (T.E.square 12 (T.E.generator (fsuc (fsuc fzero)))) ≡ G.0g
    z1 = W.At.on-zero sphere 63 (12 ∷ []) (g (fsuc (fsuc fzero))) (S.Initial.other-degree 74 62 (<→≢ (11 , refl)) _)
    z2 : T.E.evaluate (CohomologySquares sphere) g (T.E.square 14 (T.E.generator (fsuc fzero))) ≡ G.0g
    z2 = W.At.on-zero sphere 61 (14 ∷ []) (g (fsuc fzero)) (S.Initial.other-degree 74 60 (<→≢ (13 , refl)) _)
    z3 : T.E.evaluate (CohomologySquares sphere) g (T.E.square 15 (T.E.generator fzero)) ≡ G.0g
    z3 = W.At.on-zero sphere 60 (15 ∷ []) (g fzero) (S.Initial.other-degree 74 59 (<→≢ (14 , refl)) _)
    add-zero : {x y : coHomRedGr 75 ℤ/2 sphere .fst} → x ≡ G.0g → y ≡ G.0g → x G.+ y ≡ G.0g
    add-zero p q = cong₂ G._+_ p q ∙ G.+IdR G.0g
  abstract
    zero : T.E.evaluate (CohomologySquares sphere) g T.relation16 ≡ G.0g
    zero = add-zero z0 (add-zero z1 (add-zero z2 (add-zero z3 refl)))

abstract
  vanishes : {X : Pointed₀} (g : T.E.Generators (CohomologySquares X)) (f : S₊∙ 75 →∙ X)
    → coHomFun∙ 75 f (T.E.evaluate (CohomologySquares X) g T.relation16) ≡ 0ₕ∙ 75
  vanishes g f = T.E.map-evaluation (pullback f) g T.relation16 ∙ On.zero _
