{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReflectLiftedOperation where

-- Reflection of a lifted reading when restriction from the base vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Geo
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square

import EvaluateLift

module On {X L A B : Pointed₀} (q : X →∙ L) (c : A →∙ B)
  (w : B →∙ X) (v : A →∙ fiber∙ q) (e : EvaluateLift.At.p q ∘∙ v ≡ w ∘∙ c) where
  private
    module V = EvaluateLift.At q using (module E; module On; Boundary; Y; p)
    module R = V.On c w v e using (evaluate)
    module F = Square.At c V.p v w (λ x → cong (λ z → fst z x) (sym e)) using (module In; map)

  abstract
    reflects : (n : ℕ) (b : coHomRed n ℤ/2 V.Y) (db : coHomRed (suc n) ℤ/2 L) →
      V.Boundary n b db → ((x : coHomRed n ℤ/2 B) → coHomFun∙ n c x ≡ 0ₕ∙ n) →
      coHomFun∙ (suc n) R.evaluate db ≡ 0ₕ∙ _ → coHomFun∙ n v b ≡ 0ₕ∙ n
    reflects n b db bd off z = LES.Sequence.connecting-injective-if-restriction-zero c ℤ/2 n off _
      (sym (F.In.connecting-square ℤ/2 n b)
        ∙ cong (coHomFun∙ (suc n) F.map) (sym bd)
        ∙ Exact.Functor.compose ℤ/2 (suc n) F.map V.E.evaluation db ∙ z)
