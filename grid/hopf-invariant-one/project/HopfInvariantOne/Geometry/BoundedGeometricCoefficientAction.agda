{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Geometry.StableReducedOperationAction as Action
import HopfInvariantOne.Geometry.StableOperationGradedProduct as A
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tag

-- Internal grade g denotes absolute degree suc (k + g); all regradings
-- below are the canonical paths between those two conventions.
module At (X : Pointed₀) (k w : ℕ) (ample : w ≤ k) where
  private
    module T = Tag.On X using (apply; tag; cast; extract; arguments; composite; Total)
    G : ℕ → AbGroup ℓ-zero
    G n = coHomRedGr (suc n) ℤ/2 X
  H : ℕ → AbGroup ℓ-zero
  H g = G (k + g)
  small : (g e : ℕ) → g + e ≤ w → e < suc (k + g)
  small g e b = suc-≤-suc (≤-trans (≤SumRight {n = e} {k = g}) (≤-trans b (≤-trans ample (≤SumLeft {n = k} {k = g}))))
  module In (g e : ℕ) (b : g + e ≤ w) (a : A.Operations e .fst) where
    private
      module Op = Action.At.On (k + g) e (small g e b) a X using (action)
      shift : (k + g) + e ≡ k + (g + e)
      shift = sym (+-assoc k g e)
    act : AbGroupHom (H g) (H (g + e))
    act = compGroupHom Op.action (Grade.At.hom G shift)
    tag : (x : H g .fst) → T.apply (k + g) e (small g e b) a x ≡ T.tag (k + (g + e)) (act .fst x)
    tag x = T.cast shift (Op.action .fst x)
  private
    regrade : {i j : ℕ} (p : i ≡ j) (x : H i .fst) →
      T.tag (k + i) x ≡ T.tag (k + j) (subst (λ t → H t .fst) p x)
    regrade {i} p x = J (λ j p → T.tag (k + i) x ≡ T.tag (k + j) (subst (λ t → H t .fst) p x))
      (cong (T.tag (k + i)) (sym (substRefl {B = λ t → H t .fst} x))) p
  module Composite (g f e : ℕ) (lo : g + f ≤ w) (hi : (g + f) + e ≤ w) (all : g + (f + e) ≤ w)
    (a : A.Operations f .fst) (b : A.Operations e .fst) where
    private
      module I = In g f lo a using (act; tag)
      module O = In (g + f) e hi b using (act; tag)
      module M = In g (f + e) all (A.At.compose f e b a) using (act; tag)
      p : (g + f) + e ≡ g + (f + e)
      p = sym (+-assoc g f e)
      next : e < suc ((k + g) + f)
      next = subst (λ n → e < suc n) (+-assoc k g f) (small (g + f) e hi)
    abstract
      associative : (x : H g .fst) →
        subst (λ t → H t .fst) p (O.act .fst (I.act .fst x)) ≡ M.act .fst x
      associative x = T.extract (sym (regrade p (O.act .fst (I.act .fst x)))
        ∙ sym (O.tag (I.act .fst x))
        ∙ T.arguments (sym (I.tag x)) e (small (g + f) e hi) next b
        ∙ T.composite (k + g) f e (small g (f + e) all) (small g f lo) next a b x
        ∙ M.tag x)
