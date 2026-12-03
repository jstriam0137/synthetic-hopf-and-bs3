{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SteenrodIndecomposableDual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation as Expr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R

private module F₂ = AbGroupStr (ℤ/2 .snd)
module At (X : Pointed₀) (N : ℕ) where
  H = coHomRedGr N ℤ/2 X
  Dual = HomAbGroup H ℤ/2
  Tests = Σ[ d ∈ ℕ ] Σ[ i ∈ ℕ ] Σ[ p ∈ d + suc i ≡ N ] coHomRed d ℤ/2 X
  tests : AbGroupHom Dual (ΠAbGroup {X = Tests} λ _ → ℤ/2)
  tests .fst f (d , i , p , x) = f .fst (reduced-degree-map p (SqRed⁺ d (suc i) x))
  tests .snd = makeIsGroupHom λ f g → refl
  G = Group→AbGroup (kerGroup tests) (λ x y → kerGroup≡ tests (AbGroupStr.+Comm (Dual .snd) (x .fst) (y .fst)))
  eval : G .fst → H .fst → ℤ/2 .fst
  eval x = x .fst .fst
  equal : (x y : G .fst) → ((u : H .fst) → eval x u ≡ eval y u) → x ≡ y
  equal x y h = kerGroup≡ tests (GroupHom≡ (funExt h))

  module Generated (J : Type₀) (degree : J → ℕ) where
    module E = Expr.Expressions J degree
    module T = E.T
    module D = Expr.DegreeTransport {X = X}
    module By (g : T.Generators (R.CohomologySquares X)) where
      values : G .fst → (j : J) → degree j ≡ N → ℤ/2 .fst
      values v j p = eval v (reduced-degree-map p (g j))
      expression : (v : G .fst) {d : ℕ} (t : T.Term d) (p : d ≡ N) →
        eval v (reduced-degree-map p (T.evaluate (R.CohomologySquares X) g t)) ≡ E.augmentation N (values v) t p
      expression v T.zero-term p = cong (eval v) (D.degree-zero p) ∙ IsGroupHom.pres1 (v .fst .snd)
      expression v (T.generator j) p = refl
      expression v (T.sum s t) p = cong (eval v) (D.degree-additive p _ _) ∙ IsGroupHom.pres· (v .fst .snd) _ _
        ∙ cong₂ F₂._+_ (expression v s p) (expression v t p)
      expression v (T.square {d} zero t) p = cong (eval v) (D.degree-zeroth-square p _) ∙ expression v t (sym (+-zero d) ∙ p)
      expression v (T.square {d} (suc i) t) p = funExt⁻ (v .snd) (d , i , p , T.evaluate (R.CohomologySquares X) g t)
      Complete = (x : H .fst) → PT.∥ Σ[ t ∈ T.Term N ] T.evaluate (R.CohomologySquares X) g t ≡ x ∥₁
      faithful : Complete → (v w : G .fst) → values v ≡ values w → v ≡ w
      faithful cover v w e = equal v w λ x → PT.rec (F₂.is-set _ _) (λ { (t , p) →
        let q = D.degree-refl (T.evaluate (R.CohomologySquares X) g t) ∙ p in
        sym (cong (eval v) q) ∙ expression v t refl ∙ cong (λ z → E.augmentation N z t refl) e
          ∙ sym (expression w t refl) ∙ cong (eval w) q }) (cover x)
