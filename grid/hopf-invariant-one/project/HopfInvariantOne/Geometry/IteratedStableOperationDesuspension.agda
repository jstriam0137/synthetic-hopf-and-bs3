{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedStableOperationDesuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; ≤SumRight; suc-≤-suc; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
open import Cubical.HITs.Susp.Base using (Susp∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Coh
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.StableOperationSuspension as S
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

private
  H : ℕ → Pointed₀ → AbGroup ℓ-zero
  H d X = coHomRedGr d ℤ/2 X
  cast : (X : Pointed₀) {d n : ℕ} → d ≡ n → H d X .fst → H n X .fst
  cast X = subst (λ k → H k X .fst)
  down-cast : (X : Pointed₀) {d n : ℕ} (p : d ≡ n) (x : H (suc d) (Susp∙ (typ X)) .fst) →
    Coh.Suspension.down ℤ/2 n {A = X} .fst (cast (Susp∙ (typ X)) (cong suc p) x)
    ≡ cast X p (Coh.Suspension.down ℤ/2 d {A = X} .fst x)
  down-cast X {d} = J (λ n p → (x : H (suc d) (Susp∙ (typ X)) .fst) →
    Coh.Suspension.down ℤ/2 n {A = X} .fst (cast (Susp∙ (typ X)) (cong suc p) x) ≡ cast X p (Coh.Suspension.down ℤ/2 d {A = X} .fst x))
    (λ x → cong (Coh.Suspension.down ℤ/2 d {A = X} .fst) (transportRefl x) ∙ sym (transportRefl _))

in-degree : (r k : ℕ) → r + suc k ≡ suc (r + k)
in-degree = +-suc
out-degree : (r k e : ℕ) → r + (suc k + e) ≡ suc ((r + k) + e)
out-degree zero k e = refl
out-degree (suc r) k e = cong suc (out-degree r k e)

module In (k e : ℕ) (stable : e < suc k) (θ : Op.Operations e .fst) where
  high : (r : ℕ) → e < suc (r + k)
  high r = ≤-trans stable (suc-≤-suc (≤SumRight {n = k} {k = r}))
  act : (r : ℕ) (X : Pointed₀) → AbGroupHom (H (suc (r + k)) X) (H (suc ((r + k) + e)) X)
  act r X = Act.At.On.action (r + k) e (high r) θ X
  input : (r : ℕ) (X : Pointed₀) → AbGroupHom (H (suc (r + k)) (L.suspendObject r X)) (H (suc k) X)
  input zero X = idGroupHom
  input (suc r) X = compGroupHom (Coh.Suspension.down ℤ/2 (suc (r + k)) {A = L.suspendObject r X}) (input r X)
  output : (r : ℕ) (X : Pointed₀) → AbGroupHom (H (suc ((r + k) + e)) (L.suspendObject r X)) (H (suc k + e) X)
  output zero X = idGroupHom
  output (suc r) X = compGroupHom (Coh.Suspension.down ℤ/2 (suc ((r + k) + e)) {A = L.suspendObject r X}) (output r X)

  input-align : (r : ℕ) (X : Pointed₀) (z : H (r + suc k) (L.suspendObject r X) .fst) →
    input r X .fst (cast (L.suspendObject r X) (in-degree r k) z) ≡ M.desuspend r (suc k) X .fst z
  input-align zero X z = transportRefl z
  input-align (suc r) X z = cong (input r X .fst) (down-cast (L.suspendObject r X) (in-degree r k) z) ∙ input-align r X _
  output-align : (r : ℕ) (X : Pointed₀) (z : H (r + (suc k + e)) (L.suspendObject r X) .fst) →
    output r X .fst (cast (L.suspendObject r X) (out-degree r k e) z) ≡ M.desuspend r (suc k + e) X .fst z
  output-align zero X z = transportRefl z
  output-align (suc r) X z = cong (output r X .fst) (down-cast (L.suspendObject r X) (out-degree r k e) z) ∙ output-align r X _

  linear : (r : ℕ) (X : Pointed₀) (z : H (suc (r + k)) (L.suspendObject r X) .fst) →
    output r X .fst (act r (L.suspendObject r X) .fst z) ≡ act 0 X .fst (input r X .fst z)
  linear zero X z = refl
  linear (suc r) X z = cong (output r X .fst) (S.On.In.down (L.suspendObject r X) (r + k) e (high r) (high (suc r)) θ z)
    ∙ linear r X _
