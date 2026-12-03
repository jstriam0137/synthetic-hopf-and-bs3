{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SteenrodExpressionEvaluation where

-- Evaluation of a finite additive Steenrod expression is its augmentation
-- coefficient: sums add, Sq^0 is identity, and positive squares vanish.
-- The result is uniform in the expression and degree, with explicit
-- degree transport.  No completeness or resolution premise occurs here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order using (zero-<suc)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.GradedSquareSpan
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.EvaluationBilinearity as Bilinear
import HopfInvariantOne.Geometry.EvaluationOperations as Operations

private
  module F₂ = AbGroupStr (ℤ/2 .snd)

module DegreeTransport {X : Pointed ℓ-zero} where
  degree-refl : {d : ℕ} (u : coHomRed d ℤ/2 X) → reduced-degree-map refl u ≡ u
  degree-refl {d} = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ u → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
      (funExt λ x → transportRefl (u .fst x))))

  degree-composition : {d e h : ℕ} (p : d ≡ e) (q : e ≡ h) (u : coHomRed d ℤ/2 X)
    → reduced-degree-map q (reduced-degree-map p u) ≡ reduced-degree-map (p ∙ q) u
  degree-composition {d} p = J
    (λ e p → {h : ℕ} (q : e ≡ h) (u : coHomRed d ℤ/2 X)
      → reduced-degree-map q (reduced-degree-map p u) ≡ reduced-degree-map (p ∙ q) u)
    (λ q u → cong (reduced-degree-map q) (degree-refl u)
      ∙ cong (λ r → reduced-degree-map r u) (lUnit q)) p

  degree-additive : {d e : ℕ} (p : d ≡ e) (u v : coHomRed d ℤ/2 X)
    → reduced-degree-map p (u +ₕ∙ v) ≡ reduced-degree-map p u +ₕ∙ reduced-degree-map p v
  degree-additive {d} = J
    (λ e p → (u v : coHomRed d ℤ/2 X)
      → reduced-degree-map p (u +ₕ∙ v) ≡ reduced-degree-map p u +ₕ∙ reduced-degree-map p v)
    (λ u v → degree-refl (u +ₕ∙ v)
      ∙ cong₂ _+ₕ∙_ (sym (degree-refl u)) (sym (degree-refl v)))

  degree-hom : {d e : ℕ} (p : d ≡ e)
    → AbGroupHom (coHomRedGr d ℤ/2 X) (coHomRedGr e ℤ/2 X)
  degree-hom p .fst = reduced-degree-map p
  degree-hom p .snd = makeIsGroupHom (degree-additive p)

  degree-zero : {d e : ℕ} (p : d ≡ e) → reduced-degree-map p (0ₕ∙ d) ≡ 0ₕ∙ e
  degree-zero p = IsGroupHom.pres1 (degree-hom p .snd)

  degree-zeroth-square : {d e : ℕ} (p : d + 0 ≡ e) (u : coHomRed d ℤ/2 X)
    → reduced-degree-map p (SqRed⁺ d 0 u)
      ≡ reduced-degree-map (sym (+-zero d) ∙ p) u
  degree-zeroth-square {d} {e} p u =
    cong (λ r → reduced-degree-map r (SqRed⁺ d 0 u))
      (isSetℕ (d + 0) e p ((+-zero d) ∙ (sym (+-zero d) ∙ p)))
    ∙ sym (degree-composition (+-zero d) (sym (+-zero d) ∙ p) (SqRed⁺ d 0 u))
    ∙ cong (reduced-degree-map (sym (+-zero d) ∙ p)) (Operations.zeroth-square d u)

module Expressions (J : Type₀) (degree : J → ℕ) where
  module T = HopfInvariantOne.Geometry.GradedSquareSpan.Expressions J degree

  augmentation : (N : ℕ) (values : (j : J) → degree j ≡ N → ℤ/2 .fst)
    → {d : ℕ} → T.Term d → d ≡ N → ℤ/2 .fst
  augmentation N values T.zero-term p = fzero
  augmentation N values (T.generator j) p = values j p
  augmentation N values (T.sum x y) p =
    F₂._+_ (augmentation N values x p) (augmentation N values y p)
  augmentation N values (T.square {d} zero x) p =
    augmentation N values x (sym (+-zero d) ∙ p)
  augmentation N values (T.square (suc i) x) p = fzero

  module Actual (n : ℕ) {X : Pointed ℓ-zero}
    (generators : T.Generators (CohomologySquares X)) (x : πAb n X .fst) where
    module V = Eval.Evaluation ℤ/2 n
    open DegreeTransport {X = X}
    module B = Bilinear.Pairing n {X = X}
    module O = Operations.Evaluation n {X = X}

    values : (j : J) → degree j ≡ 2 + n → ℤ/2 .fst
    values j p = V.evaluate (reduced-degree-map p (generators j)) .fst x

    expression-evaluation : {d : ℕ} (t : T.Term d) (p : d ≡ 2 + n)
      → V.evaluate (reduced-degree-map p (T.evaluate (CohomologySquares X) generators t)) .fst x
        ≡ augmentation (2 + n) values t p
    expression-evaluation T.zero-term p =
      cong (λ u → V.evaluate u .fst x) (degree-zero p) ∙ B.evaluation-zero x
    expression-evaluation (T.generator j) p = refl
    expression-evaluation (T.sum u v) p =
      cong (λ z → V.evaluate z .fst x) (degree-additive p _ _)
      ∙ B.evaluation-additive _ _ x
      ∙ cong₂ F₂._+_ (expression-evaluation u p) (expression-evaluation v p)
    expression-evaluation (T.square {d} zero u) p =
      cong (λ z → V.evaluate z .fst x) (degree-zeroth-square p _)
      ∙ expression-evaluation u (sym (+-zero d) ∙ p)
    expression-evaluation (T.square {d} (suc i) u) p =
      O.positive-square-zero d (suc i) zero-<suc p _ x
