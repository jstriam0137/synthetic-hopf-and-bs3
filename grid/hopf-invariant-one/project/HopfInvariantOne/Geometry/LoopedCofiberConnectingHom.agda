{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberConnectingHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.LoopedCofiberConnectingDomain as Domain
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedSuspensionOrder as O
import HopfInvariantOne.Geometry.IteratedModTwoSuspensionOrder as Mod
import HopfInvariantOne.Geometry.RegradedCofiberDesuspension as N
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as C
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun
import HopfInvariantOne.Geometry.CofiberCounit as Cof

private
  H : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X
  S : Pointed₀ → Pointed₀
  S X = Susp∙ (typ X)

module At {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (e : Ω^→ r q ∘∙ a ≡ b ∘∙ p) (d : ℕ) where
  private
    module D = Domain.At p q r a b e using (domain; entry; factor; connecting-square)
    module M = Map.Square p q r a b e using (suspended; pull)
    Q = Cof.PointedArrow.Cofiber q
    F = Cof.PointedArrow.Cofiber p
    Y = L.loopObject r U
    eps = L.iterated-counit r U
    sp = L.suspendObject r Y
    n = r + d
    δ = Cof.connecting∙ (p .fst)
    δ' = Cof.connecting∙ (q .fst)
    o = O.order r Y
    se = suspFun∙ (eps .fst)
    sd = suspFun∙ (D.domain .fst)
    it = L.suspendArrow r D.entry
    module A₀ = C.Suspension ℤ/2 d using (up; up-natural)
    module A₁ = C.Suspension ℤ/2 n using (up; down; down-up; up-natural)
    P : {X Z : Pointed₀} (j : ℕ) → (X →∙ Z) → H Z j → H X j
    P = coHomFun∙ {G = ℤ/2}
    i = sym (+-suc r d)
    module Fun₁ = Fun.Functor ℤ/2 (suc n) using (compose)
  domain-pull : H U n → H A d
  domain-pull u = P d D.domain (Map.desuspend r d Y .fst (P n eps u))
  abstract
    connecting : (u : H U n) → M.pull (suc d) .fst (subst (H Q) i (C.Sequence.connecting q ℤ/2 n .fst u))
      ≡ C.Sequence.connecting p ℤ/2 d .fst (domain-pull u)
    connecting u = cong (Map.desuspend r (suc d) F .fst)
        (sym (substCommSlice (H Q) (H (L.suspendObject r F)) (λ j → P j M.suspended) i (P (suc n) δ' z)))
      ∙ N.agrees r d F (P (suc n) M.suspended (P (suc n) δ' z))
      ∙ cong (Mod.lower r d F) (Fun₁.compose M.suspended δ' z ∙ cong (λ h → P (suc n) h z) D.connecting-square ∙ sym (Fun₁.compose it D.factor z))
      ∙ sym (N.natural r d D.entry (P (suc n) D.factor z))
      ∙ cong (λ v → P (suc d) D.entry (Mod.lower r d (S Y) v))
        (sym (Fun₁.compose o se z) ∙ cong (P (suc n) o) (A₁.up-natural eps u))
      ∙ cong (P (suc d) D.entry) (Mod.normalize r d Y (A₁.up {A = sp} .fst v)
        ∙ cong (λ x → A₀.up .fst (Map.desuspend r d Y .fst x)) (A₁.down-up v))
      ∙ sym (Fun.Functor.compose ℤ/2 (suc d) δ sd (A₀.up {A = Y} .fst y))
      ∙ cong (P (suc d) δ) (A₀.up-natural D.domain y)
      where
      z : H (S U) (suc n)
      z = A₁.up .fst u
      v : H sp n
      v = P n eps u
      y : H Y d
      y = Map.desuspend r d Y .fst v
