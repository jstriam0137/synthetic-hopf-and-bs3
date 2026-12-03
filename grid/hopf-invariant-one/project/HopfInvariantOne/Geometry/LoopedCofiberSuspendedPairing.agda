{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberSuspendedPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.IteratedSuspendedEvaluation as S
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.RelativeLoopedProjectionSquare as Shift
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as Pair
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Rel
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map

private
  H Π : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X
  Π X d = πAb d X .fst
  cast-evaluation : (X : Pointed₀) {n m : ℕ} (p : n ≡ m) (u : H X (2 + n)) (x : Π X n) →
    E.Evaluation.evaluate ℤ/2 n u .fst x ≡ E.Evaluation.evaluate ℤ/2 m (subst (λ j → H X (2 + j)) p u) .fst (subst (Π X) p x)
  cast-evaluation X {n} = J (λ m p → (u : H X (2 + n)) (x : Π X n) → E.Evaluation.evaluate ℤ/2 n u .fst x
    ≡ E.Evaluation.evaluate ℤ/2 m (subst (λ j → H X (2 + j)) p u) .fst (subst (Π X) p x))
    (λ u x → cong₂ (λ v z → E.Evaluation.evaluate ℤ/2 n v .fst z) (sym (transportRefl u)) (sym (transportRefl x)))

module At {A B A' B' : Pointed₀} (p : A →∙ B) (q : A' →∙ B') (r : ℕ)
  (a : A →∙ (Ω^ r) A') (b : B →∙ (Ω^ r) B') (square : Ω^→ r q ∘∙ a ≡ b ∘∙ p) (n : ℕ) where
  private
    X = cofib∙ (p .fst)
    Y = cofib∙ (q .fst)
    module F = Map.Square p q r a b square using (pull; suspended)
    module P = Pair.At p (Ω^→ r q) a b (sym square) using (module S)
    i = +-suc r n
  original : H Y (r + (3 + n)) → H Y (3 + (r + n))
  original u = subst (λ j → H Y (2 + j)) i (subst (H Y) (S.degree r (suc n)) u)
  suspended-class : Π (fiber∙ p) n → Π Y (suc (r + n))
  suspended-class x = subst (Π Y) i (πAbMap (r + suc n) F.suspended .fst (S.suspend r (suc n) X .fst (Rel.relative-to-cofiber n p .fst x)))
  induced-relative : Π (fiber∙ p) n → Π (fiber∙ q) (r + n)
  induced-relative x = Shift.At.relative r n q .fst .fst (πAbMap n P.S.T.on-fiber .fst x)
  computes : (u : H Y (r + (3 + n))) (x : Π (fiber∙ p) n) →
    Rel.relative-evaluation n p (F.pull (3 + n) .fst u) .fst x ≡ E.Evaluation.evaluate ℤ/2 (suc (r + n)) (original u) .fst (suspended-class x)
  computes u x = S.Map.along r (suc n) F.suspended u (Rel.relative-to-cofiber n p .fst x)
    ∙ cast-evaluation Y i (subst (H Y) (S.degree r (suc n)) u) _
  Representatives = (x : Π (fiber∙ p) n) → suspended-class x ≡ Rel.relative-to-cofiber (r + n) q .fst (induced-relative x)
  pairing : Representatives → (u : H Y (r + (3 + n))) (x : Π (fiber∙ p) n) →
    Rel.relative-evaluation n p (F.pull (3 + n) .fst u) .fst x ≡ Rel.relative-evaluation (r + n) q (original u) .fst (induced-relative x)
  pairing representatives u x = computes u x ∙ cong (E.Evaluation.evaluate ℤ/2 (suc (r + n)) (original u) .fst) (representatives x)
