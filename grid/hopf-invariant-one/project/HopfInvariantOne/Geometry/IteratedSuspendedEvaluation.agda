{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedSuspendedEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.SuspensionEvaluation as S
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as C

private
  H : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X

degree : (r n : ℕ) → r + (2 + n) ≡ 2 + (r + n)
degree zero n = refl
degree (suc r) n = cong suc (degree r n)

suspend : (r n : ℕ) (X : Pointed₀) → AbGroupHom (πAb n X) (πAb (r + n) (L.suspendObject r X))
suspend zero n X = idGroupHom
suspend (suc r) n X = compGroupHom (suspend r n X) (S.homotopy-suspension (r + n) (L.suspendObject r X))

private
  down-cast : (X : Pointed₀) {d m : ℕ} (p : d ≡ m) (u : H (Susp∙ (typ X)) (suc d)) →
    subst (H X) p (C.Suspension.down ℤ/2 d {A = X} .fst u)
    ≡ C.Suspension.down ℤ/2 m {A = X} .fst (subst (H (Susp∙ (typ X))) (cong suc p) u)
  down-cast X = substCommSlice (λ d → H (Susp∙ (typ X)) (suc d)) (H X) (λ d → C.Suspension.down ℤ/2 d {A = X} .fst)

evaluate : (r n : ℕ) (X : Pointed₀) (u : H (L.suspendObject r X) (r + (2 + n))) (x : πAb n X .fst) →
  E.Evaluation.evaluate ℤ/2 n (M.desuspend r (2 + n) X .fst u) .fst x ≡
  E.Evaluation.evaluate ℤ/2 (r + n) (subst (H (L.suspendObject r X)) (degree r n) u) .fst (suspend r n X .fst x)
evaluate zero n X u x = cong (λ v → E.Evaluation.evaluate ℤ/2 n v .fst x) (sym (transportRefl u))
evaluate (suc r) n X u x = evaluate r n X (C.Suspension.down ℤ/2 (r + (2 + n)) {A = Y} .fst u) x
  ∙ cong (λ v → E.Evaluation.evaluate ℤ/2 j v .fst y) (down-cast Y (degree r n) u)
  ∙ sym (S.suspension-evaluation j (C.Suspension.down ℤ/2 (2 + j) {A = Y} .fst v) y)
  ∙ cong (λ a → E.Evaluation.evaluate ℤ/2 (suc j) a .fst (S.homotopy-suspension j Y .fst y)) (C.Suspension.up-down ℤ/2 (2 + j) {A = Y} v)
  where
  j = r + n
  Y = L.suspendObject r X
  y = suspend r n X .fst x
  v = subst (H (Susp∙ (typ Y))) (cong suc (degree r n)) u

module Map {X Y : Pointed₀} (r n : ℕ) (c : L.suspendObject r X →∙ Y) where
  abstract
    along : (u : H Y (r + (2 + n))) (x : πAb n X .fst) →
      E.Evaluation.evaluate ℤ/2 n (M.desuspend r (2 + n) X .fst (coHomFun∙ {G = ℤ/2} (r + (2 + n)) c u)) .fst x ≡
      E.Evaluation.evaluate ℤ/2 (r + n) (subst (H Y) (degree r n) u) .fst (πAbMap (r + n) c .fst (suspend r n X .fst x))
    along u x = evaluate r n X (coHomFun∙ {G = ℤ/2} (r + (2 + n)) c u) x
      ∙ cong (λ v → E.Evaluation.evaluate ℤ/2 (r + n) v .fst (suspend r n X .fst x))
        (substCommSlice (H Y) (H (L.suspendObject r X)) (λ d → coHomFun∙ {G = ℤ/2} d c) (degree r n) u)
      ∙ cong (λ f → f .fst (suspend r n X .fst x)) (E.Evaluation.evaluate-natural ℤ/2 (r + n) c (subst (H Y) (degree r n) u))
