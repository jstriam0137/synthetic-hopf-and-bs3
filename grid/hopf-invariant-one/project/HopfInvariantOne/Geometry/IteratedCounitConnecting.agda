{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCounitConnecting where

-- All r and every pointed arrow, using the very same omega as the
-- finite looped tower. The universal factor is independent of f; its
-- explicit one-step meridian square fixes the suspension order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CoherentCofiberCounit as O
import HopfInvariantOne.Geometry.IteratedCofiberCounit as It
import HopfInvariantOne.Geometry.LoopCounitConnecting as One

factor : ∀ {ℓ} (r : ℕ) (A : Pointed ℓ)
  → It.suspendObject r (Susp∙ (typ (It.loopObject r A))) →∙ Susp∙ (typ A)
factor zero A = idfun∙ _
factor (suc r) A = One.Universal.suspended-factor A ∘∙ suspFun∙ (factor r (Ω A) .fst)

private
  sf : ∀ {ℓ} {X Y Z : Pointed ℓ} (h : Y →∙ Z) (g : X →∙ Y)
    → suspFun∙ ((h ∘∙ g) .fst) ≡ suspFun∙ (h .fst) ∘∙ suspFun∙ (g .fst)
  sf h g = ΣPathP (suspFunComp (h .fst) (g .fst) , rUnit refl)

square : ∀ {ℓ} {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → C.connecting∙ (f .fst) ∘∙ It.omega r f
    ≡ factor r A ∘∙ It.suspendArrow r (C.connecting∙ (It.loopArrow r f .fst))
square zero f = ∘∙-idˡ (C.connecting∙ (f .fst)) ∙ sym (∘∙-idʳ (C.connecting∙ (f .fst)))
square {A = A} (suc r) f =
  sym (∘∙-assoc (C.connecting∙ (f .fst)) (O.PointedArrow.omega f) sw)
  ∙ cong (_∘∙ sw) (One.square f)
  ∙ ∘∙-assoc first (suspFun∙ (next .fst)) sw
  ∙ cong (first ∘∙_) (sym (sf next w))
  ∙ cong (λ u → first ∘∙ suspFun∙ (u .fst)) (square r (Ω→ f))
  ∙ cong (first ∘∙_) (sf rest last)
  ∙ sym (∘∙-assoc first (suspFun∙ (rest .fst)) (suspFun∙ (last .fst)))
  where
  first = One.Universal.suspended-factor A
  next = C.connecting∙ (Ω→ f .fst)
  w = It.omega r (Ω→ f)
  sw = suspFun∙ (w .fst)
  rest = factor r (Ω A)
  last = It.suspendArrow r (C.connecting∙ (It.loopArrow r (Ω→ f) .fst))
