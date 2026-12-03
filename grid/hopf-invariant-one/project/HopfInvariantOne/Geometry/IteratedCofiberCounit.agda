{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberCounit where

-- Iterate the actual coherent counit and its specified-nullhomotopy
-- evaluation law.  The looped nullhomotopies below are constructed from
-- the original cone by the full pointed mapping-out equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_)
open import HopfInvariantOne.Geometry.CofiberCounit using (counit)
import HopfInvariantOne.Geometry.CofiberCounit as Previous
open import HopfInvariantOne.Geometry.CofiberCounitNaturality
  using (PointedCone; pointedConeMappingIso)
import HopfInvariantOne.Geometry.CoherentCofiberCounit as Coherent

private
  variable
    ℓ : Level

module OneStep {A B P : Pointed ℓ} (f : A →∙ B) (q : B →∙ P)
  (h : q ∘∙ f ≡ const∙ A P) where

  private
    module C = Coherent.PointedArrow f

    raw-cone : PointedCone (Ω→ f) (Ω P)
    raw-cone = Iso.inv (pointedConeMappingIso (Ω→ f) (Ω P))
      (C.loop-extension q h)

    codomain : raw-cone .fst ≡ Ω→ q
    codomain = →∙Homogeneous≡ (isHomogeneousPath _ _) (C.loop-codomain q h)

  looped-null : Ω→ q ∘∙ Ω→ f ≡ const∙ (Ω A) (Ω P)
  looped-null = subst (λ u → u ∘∙ Ω→ f ≡ const∙ (Ω A) (Ω P))
    codomain (raw-cone .snd)

  looped-cone : PointedCone (Ω→ f) (Ω P)
  looped-cone = Ω→ q , looped-null

  private
    normalized-cone : raw-cone ≡ looped-cone
    normalized-cone = ΣPathP (codomain , toPathP refl)

  looped-extension : cofib∙ (Ω→ f .fst) →∙ Ω P
  looped-extension = Previous.PointedArrow.specified-extension (Ω→ f) (Ω→ q) looped-null

  looped-extension-computation : looped-extension ≡ C.loop-extension q h
  looped-extension-computation =
    cong (Iso.fun (pointedConeMappingIso (Ω→ f) (Ω P))) (sym normalized-cone)
    ∙ Iso.sec (pointedConeMappingIso (Ω→ f) (Ω P)) (C.loop-extension q h)

  evaluation : Previous.PointedArrow.specified-extension f q h ∘∙ C.omega
    ≡ counit P ∘∙ suspFun∙ (looped-extension .fst)
  evaluation = C.evaluation q h
    ∙ cong (λ u → counit P ∘∙ suspFun∙ (u .fst))
        (sym looped-extension-computation)

-- The recursion peels off the first actual loop functor.  This order
-- keeps the source and target of every finite-stage construction
-- definitionally aligned; loopObject-library records the usual Ω^r type.
loopObject : ℕ → Pointed ℓ → Pointed ℓ
loopObject zero A = A
loopObject (suc r) A = loopObject r (Ω A)

loopArrow : {A B : Pointed ℓ} (r : ℕ) → (A →∙ B) → loopObject r A →∙ loopObject r B
loopArrow zero f = f
loopArrow (suc r) f = loopArrow r (Ω→ f)

private
  loopObject-step : (r : ℕ) (A : Pointed ℓ)
    → loopObject r (Ω A) ≡ Ω (loopObject r A)
  loopObject-step zero A = refl
  loopObject-step (suc r) A = loopObject-step r (Ω A)

loopObject-library : (r : ℕ) (A : Pointed ℓ) → loopObject r A ≡ (Ω^ r) A
loopObject-library zero A = refl
loopObject-library (suc r) A = loopObject-step r A ∙ cong Ω (loopObject-library r A)

suspendObject : ℕ → Pointed ℓ → Pointed ℓ
suspendObject zero A = A
suspendObject (suc r) A = Susp∙ (typ (suspendObject r A))

suspendArrow : {A B : Pointed ℓ} (r : ℕ) → (A →∙ B) → suspendObject r A →∙ suspendObject r B
suspendArrow zero f = f
suspendArrow (suc r) f = suspFun∙ (suspendArrow r f .fst)

iterated-null : {A B P : Pointed ℓ} (r : ℕ) (f : A →∙ B) (q : B →∙ P)
  (h : q ∘∙ f ≡ const∙ A P)
  → loopArrow r q ∘∙ loopArrow r f ≡ const∙ (loopObject r A) (loopObject r P)
iterated-null zero f q h = h
iterated-null (suc r) f q h = iterated-null r (Ω→ f) (Ω→ q) (OneStep.looped-null f q h)

iterated-extension : {A B P : Pointed ℓ} (r : ℕ) (f : A →∙ B) (q : B →∙ P)
  (h : q ∘∙ f ≡ const∙ A P)
  → cofib∙ (loopArrow r f .fst) →∙ loopObject r P
iterated-extension r f q h = Previous.PointedArrow.specified-extension
  (loopArrow r f) (loopArrow r q) (iterated-null r f q h)

omega : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → suspendObject r (cofib∙ (loopArrow r f .fst)) →∙ cofib∙ (f .fst)
omega zero f = idfun∙ (cofib∙ (f .fst))
omega (suc r) f = Coherent.PointedArrow.omega f ∘∙ suspFun∙ (omega r (Ω→ f) .fst)

iterated-counit : (r : ℕ) (P : Pointed ℓ)
  → suspendObject r (loopObject r P) →∙ P
iterated-counit zero P = idfun∙ P
iterated-counit (suc r) P = counit P ∘∙ suspFun∙ (iterated-counit r (Ω P) .fst)

private
  suspend-composition : {X Y Z : Pointed ℓ} (f : Y →∙ Z) (g : X →∙ Y)
    → suspFun∙ ((f ∘∙ g) .fst) ≡ suspFun∙ (f .fst) ∘∙ suspFun∙ (g .fst)
  suspend-composition f g = ΣPathP (suspFunComp (f .fst) (g .fst) , rUnit refl)

evaluation : {A B P : Pointed ℓ} (r : ℕ) (f : A →∙ B) (q : B →∙ P)
  (h : q ∘∙ f ≡ const∙ A P)
  → Previous.PointedArrow.specified-extension f q h ∘∙ omega r f
    ≡ iterated-counit r P ∘∙ suspendArrow r (iterated-extension r f q h)
evaluation zero f q h =
  ∘∙-idˡ (Previous.PointedArrow.specified-extension f q h)
  ∙ sym (∘∙-idʳ (Previous.PointedArrow.specified-extension f q h))
evaluation {P = P} (suc r) f q h =
  sym (∘∙-assoc p (Coherent.PointedArrow.omega f) (suspFun∙ (w .fst)))
  ∙ cong (_∘∙ suspFun∙ (w .fst)) (OneStep.evaluation f q h)
  ∙ ∘∙-assoc (counit P) (suspFun∙ (p₁ .fst)) (suspFun∙ (w .fst))
  ∙ cong (counit P ∘∙_) (sym (suspend-composition p₁ w))
  ∙ cong (λ v → counit P ∘∙ suspFun∙ (v .fst))
      (evaluation r (Ω→ f) (Ω→ q) (OneStep.looped-null f q h))
  ∙ cong (counit P ∘∙_) (suspend-composition e pᵣ)
  ∙ sym (∘∙-assoc (counit P) (suspFun∙ (e .fst)) (suspFun∙ (pᵣ .fst)))
  where
  p = Previous.PointedArrow.specified-extension f q h
  p₁ = OneStep.looped-extension f q h
  w = omega r (Ω→ f)
  e = iterated-counit r (Ω P)
  pᵣ = suspendArrow r (iterated-extension r (Ω→ f) (Ω→ q) (OneStep.looped-null f q h))
