{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiberSquareNaturality where

-- Actual maps on homotopy fibers from specified pointed arrow squares.
-- The canonical loop-to-fiber boundary is natural on representatives;
-- after at least one loop this is a full pointed equality, using the
-- proved homogeneity of the actual fiber of a looped arrow.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω→∘∙)
import Cubical.Homotopy.Group.LES as LES
open import HopfInvariantOne.Geometry.RawArrowSquareNaturality
  using (pointed-transport; pointed-transport-refl; family-naturality)

private
  variable
    ℓ : Level

projection : {A B : Pointed ℓ} (f : A →∙ B) → fiber∙ f →∙ A
projection f = fst , refl

boundary : {A B : Pointed ℓ} (f : A →∙ B) → Ω B →∙ fiber∙ f
boundary f = LES.ΩLES.ΩB→fibΩ^f f zero

post-fiber : {A B C : Pointed ℓ} (f : A →∙ B) (b : B →∙ C)
  → fiber∙ f →∙ fiber∙ (b ∘∙ f)
post-fiber f b .fst (x , null) = x , cong (b .fst) null ∙ b .snd
post-fiber f b .snd = refl

pre-fiber : {A B C : Pointed ℓ} (g : B →∙ C) (a : A →∙ B)
  → fiber∙ (g ∘∙ a) →∙ fiber∙ g
pre-fiber g a .fst (x , null) = a .fst x , null
pre-fiber g a .snd i = a .snd i , compPath-filler'
  (cong (g .fst) (a .snd)) (g .snd) (~ i)

post-projection : {A B C : Pointed ℓ} (f : A →∙ B) (b : B →∙ C)
  → projection (b ∘∙ f) ∘∙ post-fiber f b ≡ projection f
post-projection f b = ΣPathP (refl , sym (rUnit refl))

pre-projection : {A B C : Pointed ℓ} (g : B →∙ C) (a : A →∙ B)
  → projection g ∘∙ pre-fiber g a ≡ a ∘∙ projection (g ∘∙ a)
pre-projection g a = ΣPathP (refl , sym (rUnit (a .snd)) ∙ lUnit (a .snd))

private
  post-conjugation : {D : Type ℓ} {x y z : D}
    (p : x ≡ y) (q : y ≡ y) (r : y ≡ z)
    → (p ∙ q) ∙ r ≡ (p ∙ r) ∙ (sym r ∙∙ q ∙∙ r)
  post-conjugation p q r = J
    (λ z r → (p ∙ q) ∙ r ≡ (p ∙ r) ∙ (sym r ∙∙ q ∙∙ r))
    (sym (rUnit (p ∙ q)) ∙ cong₂ _∙_ (rUnit p) (rUnit q)) r

post-boundary-point : {A B C : Pointed ℓ} (f : A →∙ B) (b : B →∙ C)
  (p : typ (Ω B))
  → post-fiber f b .fst (boundary f .fst p)
    ≡ boundary (b ∘∙ f) .fst (Ω→ b .fst p)
post-boundary-point f b p = ΣPathP (refl ,
  cong (_∙ b .snd) (cong-∙ (b .fst) (f .snd) p)
  ∙ post-conjugation (cong (b .fst) (f .snd)) (cong (b .fst) p) (b .snd))

pre-boundary-point : {A B C : Pointed ℓ} (g : B →∙ C) (a : A →∙ B)
  (p : typ (Ω C))
  → pre-fiber g a .fst (boundary (g ∘∙ a) .fst p) ≡ boundary g .fst p
pre-boundary-point {A = A} g a p =
  (λ i → a .fst (pt A) , sym (assoc (cong (g .fst) (a .snd)) (g .snd) p) i)
  ∙ (λ i → a .snd i , compPath-filler'
      (cong (g .fst) (a .snd)) (g .snd ∙ p) (~ i))

module ArrowPath {A B : Pointed ℓ} (f g : A →∙ B) (p : f ≡ g) where

  on-fiber : fiber∙ f →∙ fiber∙ g
  on-fiber = pointed-transport (cong fiber∙ p)

  projection-square : projection g ∘∙ on-fiber ≡ projection f
  projection-square =
    sym (family-naturality fiber∙ (λ _ → A) projection p)
    ∙ cong (_∘∙ projection f) (pointed-transport-refl A)
    ∙ ∘∙-idʳ (projection f)

  boundary-square : on-fiber ∘∙ boundary f ≡ boundary g
  boundary-square = family-naturality (λ _ → Ω B) fiber∙ boundary p
    ∙ cong (boundary g ∘∙_) (pointed-transport-refl (Ω B))
    ∙ ∘∙-idˡ (boundary g)

module Square {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
  (square : b ∘∙ f ≡ g ∘∙ a) where

  private
    post = post-fiber f b
    pre = pre-fiber g a
    module P = ArrowPath (b ∘∙ f) (g ∘∙ a) square

  on-fiber : fiber∙ f →∙ fiber∙ g
  on-fiber = pre ∘∙ (P.on-fiber ∘∙ post)

  projection-square : projection g ∘∙ on-fiber ≡ a ∘∙ projection f
  projection-square =
    sym (∘∙-assoc (projection g) pre (P.on-fiber ∘∙ post))
    ∙ cong (_∘∙ (P.on-fiber ∘∙ post)) (pre-projection g a)
    ∙ ∘∙-assoc a (projection (g ∘∙ a)) (P.on-fiber ∘∙ post)
    ∙ cong (a ∘∙_) (sym (∘∙-assoc (projection (g ∘∙ a)) P.on-fiber post))
    ∙ cong (λ h → a ∘∙ (h ∘∙ post)) P.projection-square
    ∙ cong (a ∘∙_) (post-projection f b)

  boundary-point : (p : typ (Ω B))
    → on-fiber .fst (boundary f .fst p) ≡ boundary g .fst (Ω→ b .fst p)
  boundary-point p =
    cong (pre .fst ∘ P.on-fiber .fst) (post-boundary-point f b p)
    ∙ cong (pre .fst) (funExt⁻ (cong fst P.boundary-square) (Ω→ b .fst p))
    ∙ pre-boundary-point g a (Ω→ b .fst p)

  boundary-square : isHomogeneous (fiber∙ g)
    → on-fiber ∘∙ boundary f ≡ boundary g ∘∙ Ω→ b
  boundary-square homogeneous = →∙Homogeneous≡ homogeneous (funExt boundary-point)

loop-composition : {A B C : Pointed ℓ} (r : ℕ) (g : B →∙ C) (f : A →∙ B)
  → Ω^→ r (g ∘∙ f) ≡ Ω^→ r g ∘∙ Ω^→ r f
loop-composition zero g f = refl
loop-composition (suc r) g f = cong Ω→ (loop-composition r g f)
  ∙ Ω→∘∙ (Ω^→ r g) (Ω^→ r f)

module LoopedSquare {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
  (square : b ∘∙ f ≡ g ∘∙ a) (n : ℕ) where

  looped-square : Ω^→ (suc n) b ∘∙ Ω^→ (suc n) f
    ≡ Ω^→ (suc n) g ∘∙ Ω^→ (suc n) a
  looped-square = sym (loop-composition (suc n) b f)
    ∙ cong (Ω^→ (suc n)) square
    ∙ loop-composition (suc n) g a

  module Induced = Square (Ω^→ (suc n) f) (Ω^→ (suc n) g)
    (Ω^→ (suc n) a) (Ω^→ (suc n) b) looped-square

  on-fiber = Induced.on-fiber
  projection-square = Induced.projection-square

  -- The boundary is exactly the pinned normalized ΩLES boundary at the
  -- displayed loop level.  There is no unstated boundary convention.
  boundary-square : on-fiber ∘∙ LES.ΩLES.ΩB→fibΩ^f f (suc n)
    ≡ LES.ΩLES.ΩB→fibΩ^f g (suc n) ∘∙ Ω^→ (suc (suc n)) b
  boundary-square = Induced.boundary-square (LES.isHomogeneousΩ^→fib n g)
