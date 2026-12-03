{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.DyadicSpanReflection where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five

module E = Gr.Expressions (Fin 5) (λ j → suc (Five.shift j))
open Gr.SquareGroups
open Gr.SquareMap

shiftBy : ℕ → Gr.SquareGroups → Gr.SquareGroups
shiftBy zero M = M
shiftBy (suc n) M = shiftBy n (Gr.shift M)
shiftMap : (n : ℕ) {M N : Gr.SquareGroups} → Gr.SquareMap M N → Gr.SquareMap (shiftBy n M) (shiftBy n N)
shiftMap zero f = f
shiftMap (suc n) f = shiftMap n (Gr.shift-map f)

module At (M : Gr.SquareGroups) (x : M .groups 0 .fst) where
  generators : E.Generators M
  generators j = M .squares 0 (suc (Five.shift j)) .fst x
  Covers = (v : M .groups 16 .fst) → PT.∥ Σ[ t ∈ E.Term 16 ] E.evaluate M generators t ≡ v ∥₁

module Along {M N : Gr.SquareGroups} (f : Gr.SquareMap M N) (x : M .groups 0 .fst) (y : N .groups 0 .fst)
  (fund : f .component 0 .fst x ≡ y)
  (inj : (p q : M .groups 16 .fst) → f .component 16 .fst p ≡ f .component 16 .fst q → p ≡ q) where
  private
    g = At.generators M x
    h = At.generators N y
    same : (j : Fin 5) → f .component (suc (Five.shift j)) .fst (g j) ≡ h j
    same j = f .commutes 0 (suc (Five.shift j)) x ∙ cong (N .squares 0 (suc (Five.shift j)) .fst) fund
  abstract
    transfer : At.Covers N y → At.Covers M x
    transfer cover v = PT.map (λ { (t , p) → t ,
      inj (E.evaluate M g t) v (E.map-evaluation f g t ∙ E.generators-evaluation N _ h same t ∙ p) }) (cover (f .component 16 .fst v))
