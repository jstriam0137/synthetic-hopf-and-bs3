{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Coh
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
open import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap using (desuspend)

private
  susp-comp : {A B D : Pointed₀} (f : B →∙ D) (g : A →∙ B) →
    suspFun∙ ((f ∘∙ g) .fst) ≡ suspFun∙ (f .fst) ∘∙ suspFun∙ (g .fst)
  susp-comp f g = ΣPathP (suspFunComp (f .fst) (g .fst) , rUnit refl)

suspend-comp : {A B D : Pointed₀} (r : ℕ) (f : B →∙ D) (g : A →∙ B) →
  L.suspendArrow r (f ∘∙ g) ≡ L.suspendArrow r f ∘∙ L.suspendArrow r g
suspend-comp zero f g = refl
suspend-comp (suc r) f g = cong (λ h → suspFun∙ (h .fst)) (suspend-comp r f g)
  ∙ susp-comp (L.suspendArrow r f) (L.suspendArrow r g)

counit-natural : {X Y : Pointed₀} (r : ℕ) (f : X →∙ Y) →
  f ∘∙ L.iterated-counit r X ≡ L.iterated-counit r Y ∘∙ L.suspendArrow r (L.loopArrow r f)
counit-natural zero f = ∘∙-idˡ f ∙ sym (∘∙-idʳ f)
counit-natural {X} {Y} (suc r) f =
  sym (∘∙-assoc f (C.counit X) (suspFun∙ (u .fst)))
  ∙ cong (_∘∙ suspFun∙ (u .fst)) (C.counit-natural f)
  ∙ ∘∙-assoc (C.counit Y) (suspFun∙ (Ω→ f .fst)) (suspFun∙ (u .fst))
  ∙ cong (C.counit Y ∘∙_) (sym (susp-comp (Ω→ f) u))
  ∙ cong (λ h → C.counit Y ∘∙ suspFun∙ (h .fst)) (counit-natural r (Ω→ f))
  ∙ cong (C.counit Y ∘∙_) (susp-comp v m)
  ∙ sym (∘∙-assoc (C.counit Y) (suspFun∙ (v .fst)) (suspFun∙ (m .fst)))
  where
  u = L.iterated-counit r (Ω X)
  v = L.iterated-counit r (Ω Y)
  m = L.suspendArrow r (L.loopArrow r (Ω→ f))

down-natural : {X Y : Pointed₀} (r d : ℕ) (f : X →∙ Y) (x : coHomRed (r + d) ℤ/2 (L.suspendObject r Y)) →
  coHomFun∙ d f (desuspend r d Y .fst x) ≡ desuspend r d X .fst (coHomFun∙ (r + d) (L.suspendArrow r f) x)
down-natural zero d f x = refl
down-natural {X} {Y} (suc r) d f x =
  down-natural r d f (Coh.Suspension.down ℤ/2 (r + d) {A = L.suspendObject r Y} .fst x)
  ∙ cong (desuspend r d X .fst) (Coh.Suspension.down-natural ℤ/2 (r + d) (L.suspendArrow r f) x)
