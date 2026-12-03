{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LayerDifferentialCompatibility where

-- The actual relative first differential and the actual cofiber-layer
-- differential satisfy the suspension comparison square.  All boundaries,
-- quotient point paths and cone paths are the specified canonical ones.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom)
open import Cubical.HITs.Pushout.Base using (cofib∙; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; merid; suspFun; suspFun∙)
open import Cubical.HITs.Susp.Properties using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω→∘∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
import HopfInvariantOne.Geometry.FiberSquareNaturality as FS
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.RelativeConnectingCompatibility as RC

private
  variable
    ℓ : Level

suspension-unit-natural-point : {A B : Pointed ℓ} (f : A →∙ B) (a : typ A)
  → Ω→ (suspFun∙ (f .fst)) .fst (toSuspPointed A .fst a)
    ≡ toSuspPointed B .fst (f .fst a)
suspension-unit-natural-point {A = A} f a =
  sym (rUnit (cong (suspFun (f .fst)) (toSuspPointed A .fst a)))
  ∙ cong-∙ (suspFun (f .fst)) (merid a) (sym (merid (pt A)))
  ∙ cong (merid (f .fst a) ∙_) (cong (λ b → sym (merid b)) (f .snd))

suspension-unit-natural : {A B : Pointed ℓ} (f : A →∙ B)
  → Ω→ (suspFun∙ (f .fst)) ∘∙ toSuspPointed A ≡ toSuspPointed B ∘∙ f
suspension-unit-natural f = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt (suspension-unit-natural-point f))

module Quotient {A B : Pointed ℓ} (f : A →∙ B) where
  module C = CG.Cogap f

  relative-boundary-point : (p : typ (Ω B))
    → C.relative-loop .fst (FS.boundary f .fst p) ≡ Ω→ C.quotient .fst p
  relative-boundary-point p =
    cong (λ z → push (pt A) ∙ z ∙ C.quotient .snd)
      (cong-∙ inr (f .snd) p)
    ∙ assoc (push (pt A)) (cong inr (f .snd) ∙ cong inr p) (C.quotient .snd)
    ∙ cong (_∙ C.quotient .snd)
      (assoc (push (pt A)) (cong inr (f .snd)) (cong inr p))
    ∙ cong (λ z → (z ∙ cong inr p) ∙ C.quotient .snd)
      (sym (symDistr (cong inr (sym (f .snd))) (sym (push (pt A)))))
    ∙ sym (doubleCompPath-elim (sym (C.quotient .snd)) (cong inr p) (C.quotient .snd))

  relative-boundary-square : C.relative-loop ∘∙ FS.boundary f ≡ Ω→ C.quotient
  relative-boundary-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt relative-boundary-point)

module Differential {A B C : Pointed ℓ} (f : A →∙ B) (g : B →∙ C) where
  module F = CG.Cogap f
  module G = CG.Cogap g
  module Q = Quotient f
  module R = RC.Compatibility g

  relative-differential : Ω (fiber∙ g) →∙ fiber∙ f
  relative-differential = FS.boundary f ∘∙ Ω→ (FS.projection g)

  layer-differential : cofib∙ (g .fst) →∙ Susp∙ (typ (cofib∙ (f .fst)))
  layer-differential = suspFun∙ (F.quotient .fst) ∘∙ connecting∙ (g .fst)

  layer-on-relative-point : (x : typ (fiber∙ g))
    → Ω→ layer-differential .fst (G.relative-loop .fst x)
      ≡ toSuspPointed (cofib∙ (f .fst)) .fst (F.quotient .fst (FS.projection g .fst x))
  layer-on-relative-point (b , p) =
    Ω→∘ (suspFun∙ (F.quotient .fst)) (connecting∙ (g .fst)) (G.relative-loop .fst (b , p))
    ∙ cong (Ω→ (suspFun∙ (F.quotient .fst)) .fst) (R.connecting-on-representative b p)
    ∙ suspension-unit-natural-point F.quotient b

  layer-on-relative-square : Ω→ layer-differential ∘∙ G.relative-loop
    ≡ toSuspPointed (cofib∙ (f .fst)) ∘∙ (F.quotient ∘∙ FS.projection g)
  layer-on-relative-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt layer-on-relative-point)

  differential-comparison : Ω→ (Ω→ layer-differential) ∘∙ Ω→ G.relative-loop
    ≡ Ω→ (toSuspPointed (cofib∙ (f .fst))) ∘∙ (F.relative-loop ∘∙ relative-differential)
  differential-comparison =
    sym (Ω→∘∙ (Ω→ layer-differential) G.relative-loop)
    ∙ cong Ω→ layer-on-relative-square
    ∙ Ω→∘∙ (toSuspPointed (cofib∙ (f .fst))) (F.quotient ∘∙ FS.projection g)
    ∙ cong (Ω→ (toSuspPointed (cofib∙ (f .fst))) ∘∙_)
      (Ω→∘∙ F.quotient (FS.projection g))
    ∙ cong (λ h → Ω→ (toSuspPointed (cofib∙ (f .fst))) ∘∙ (h ∘∙ Ω→ (FS.projection g)))
      (sym Q.relative-boundary-square)
    ∙ cong (Ω→ (toSuspPointed (cofib∙ (f .fst))) ∘∙_)
      (∘∙-assoc F.relative-loop (FS.boundary f) (Ω→ (FS.projection g)))

  differential-homotopy-comparison : (n : ℕ)
    → compGroupHom (πAbMap n (Ω→ G.relative-loop)) (πAbMap n (Ω→ (Ω→ layer-differential)))
      ≡ compGroupHom (πAbMap n (F.relative-loop ∘∙ relative-differential))
        (πAbMap n (Ω→ (toSuspPointed (cofib∙ (f .fst)))))
  differential-homotopy-comparison n = GroupHom≡ (funExt
    (πAbMap-square n (Ω→ G.relative-loop) (Ω→ (toSuspPointed (cofib∙ (f .fst))))
      (F.relative-loop ∘∙ relative-differential) (Ω→ (Ω→ layer-differential))
      differential-comparison))
