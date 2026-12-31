{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvaluateLift where

-- A square with the inclusion of the fibre gives a map from the
-- source cone to the observation space. Nonzero pullback of a
-- transgression along this map detects the chosen lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Geo
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square

module At {X L : Pointed₀} (q : X →∙ L) where
  Y = fiber∙ q
  p : Y →∙ X
  p = fst , refl
  module E = Geo.Evaluation q
  module D (n : ℕ) = LES.Sequence p ℤ/2 n

  Boundary : (n : ℕ) → coHomRed n ℤ/2 Y → coHomRed (suc n) ℤ/2 L → Type
  Boundary n b db = coHomFun∙ (suc n) E.evaluation db ≡ fst (D.connecting n) b

  module On {A C : Pointed₀} (c : A →∙ C) (w : C →∙ X)
    (v : A →∙ Y) (square : p ∘∙ v ≡ w ∘∙ c) where
    module B = PointedArrow c
    private module F = Square.At c p v w (λ x → cong (λ z → fst z x) (sym square))

    evaluate : B.Cofiber →∙ L
    evaluate = E.evaluation ∘∙ F.map

    abstract
      restrict : (n : ℕ) (x : coHomRed n ℤ/2 L) →
        coHomFun∙ n B.quotient (coHomFun∙ n evaluate x) ≡ coHomFun∙ n w (coHomFun∙ n q x)
      restrict n x = U.compose B.quotient evaluate x
        ∙ U.homotopy (evaluate ∘∙ B.quotient) (q ∘∙ w) (λ _ → refl) x
        ∙ sym (U.compose w q x)
        where module U = Exact.Functor ℤ/2 n

      detects : (n : ℕ) (b : coHomRed n ℤ/2 Y) (db : coHomRed (suc n) ℤ/2 L) →
        Boundary n b db → ¬ (coHomFun∙ (suc n) evaluate db ≡ 0ₕ∙ _) →
        ¬ (coHomFun∙ n v b ≡ 0ₕ∙ _)
      detects n b db bd nz zero = nz
        (sym (Exact.Functor.compose ℤ/2 (suc n) F.map E.evaluation db)
          ∙ cong (coHomFun∙ (suc n) F.map) bd
          ∙ F.In.connecting-square ℤ/2 n b
          ∙ cong (fst U.connecting) zero ∙ IsGroupHom.pres1 (snd U.connecting))
        where module U = LES.Sequence c ℤ/2 n
