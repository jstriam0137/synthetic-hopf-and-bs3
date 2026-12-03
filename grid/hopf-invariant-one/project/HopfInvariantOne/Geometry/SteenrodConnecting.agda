{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SteenrodConnecting where

-- Conventional squares, including their entire zero extension, commute
-- with the actual additive suspension, cofiber boundary and layer
-- differential.  The proof uses the proved all-coefficient linear
-- Cartan identity, not a stability or connecting-linearity assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.CoefficientWordStability using (C-linear)
open import HopfInvariantOne.Geometry.EMCircleDetection using (circle-loop)
open import HopfInvariantOne.Geometry.CircleCupEquivalence
open import HopfInvariantOne.Geometry.CircleSuspensionStability
  using (cup-loop; cup-loop∙; circle-loop-natural; cup-suspend)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red)
open import HopfInvariantOne.Geometry.SuspensionNormalization
  using (standard-suspension; cup-suspension-standard)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC

private
  variable
    ℓ ℓ' ℓ'' : Level

Sq⁺∙ : (n i : ℕ) → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (n + i)
Sq⁺∙ n i = Sq⁺ n i , Sq⁺-zero n i

Sq⁺-circle : (n i : ℕ) (x : EM ℤ/2 n)
  → Sq⁺∙ (suc n) i ∘∙ cup-circle n x
    ≡ cup-circle (n + i) (Sq⁺ n i x)
Sq⁺-circle n i x = →∙Homogeneous≡ (isHomogeneousEM (suc (n + i)))
  (funExt λ s → C-linear n (circle-generator .fst s) x
    (circle-generator-square-zero s) (n + i))

Sq⁺-loop-point : (n i : ℕ) (x : EM ℤ/2 n)
  → Ω→ (Sq⁺∙ (suc n) i) .fst (cup-loop n x)
    ≡ cup-loop (n + i) (Sq⁺ n i x)
Sq⁺-loop-point n i x =
  sym (circle-loop-natural (Sq⁺∙ (suc n) i) (cup-circle n x))
  ∙ cong circle-loop (Sq⁺-circle n i x)

private
  adjoint-target : {X : Pointed ℓ} {Y : Pointed ℓ'} {Z : Pointed ℓ''}
    (u : X →∙ Ω Y) (v : Y →∙ Z)
    → v ∘∙ Iso.fun ΩSuspAdjointIso u
      ≡ Iso.fun ΩSuspAdjointIso (Ω→ v ∘∙ u)
  adjoint-target {X = X} {Y = Y} {Z = Z} u = →∙J
    (λ z v → v ∘∙ Iso.fun ΩSuspAdjointIso u
      ≡ Iso.fun ΩSuspAdjointIso (Ω→ v ∘∙ u))
    (λ V → ΣPathP
      ((funExt λ
        { north → refl
        ; south → refl
        ; (merid x j) → λ i → rUnit (cong V (u .fst x)) i j })
        , sym (rUnit refl)))

Sq⁺-cup-suspend : {A : Pointed ℓ} (n i : ℕ) (f : A →∙ EM∙ ℤ/2 n)
  → Sq⁺∙ (suc n) i ∘∙ cup-suspend n f
    ≡ cup-suspend (n + i) (Sq⁺∙ n i ∘∙ f)
Sq⁺-cup-suspend n i f =
  adjoint-target (cup-loop∙ n ∘∙ f) (Sq⁺∙ (suc n) i)
  ∙ cong (Iso.fun ΩSuspAdjointIso)
    (→∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ a → Sq⁺-loop-point n i (f .fst a)))

SqRed⁺ : {A : Pointed ℓ} (n i : ℕ)
  → coHomRed n ℤ/2 A → coHomRed (n + i) ℤ/2 A
SqRed⁺ n i = ST.map (Sq⁺∙ n i ∘∙_)

SqRed⁺Hom : {A : Pointed ℓ} (n i : ℕ)
  → AbGroupHom (coHomRedGr n ℤ/2 A) (coHomRedGr (n + i) ℤ/2 A)
SqRed⁺Hom n i .fst = SqRed⁺ n i
SqRed⁺Hom n i .snd = makeIsGroupHom
  (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (n + i))
      (funExt λ a → Sq⁺-additive n i (f .fst a) (g .fst a)))))

SqRed⁺-natural : {A : Pointed ℓ} {B : Pointed ℓ'} (n i : ℕ)
  (f : A →∙ B) (x : coHomRed n ℤ/2 B)
  → coHomFun∙ (n + i) f (SqRed⁺ n i x)
    ≡ SqRed⁺ n i (coHomFun∙ n f x)
SqRed⁺-natural n i f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ h → cong ST.∣_∣₂ (∘∙-assoc (Sq⁺∙ n i) h f))

SqRed⁺-cup-suspension : {A : Pointed ℓ}
  (n i : ℕ) (x : coHomRed n ℤ/2 A)
  → SqRed⁺ (suc n) i (cup-suspension-red n x)
    ≡ cup-suspension-red (n + i) (SqRed⁺ n i x)
SqRed⁺-cup-suspension n i = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (Sq⁺-cup-suspend n i f))

SqRed⁺-standard-suspension : {A : Pointed ℓ}
  (n i : ℕ) (x : coHomRed n ℤ/2 A)
  → SqRed⁺ (suc n) i (standard-suspension n .fst x)
    ≡ standard-suspension (n + i) .fst (SqRed⁺ n i x)
SqRed⁺-standard-suspension n i x =
  cong (SqRed⁺ (suc n) i) (sym (cup-suspension-standard n x))
  ∙ SqRed⁺-cup-suspension n i x
  ∙ cup-suspension-standard (n + i) (SqRed⁺ n i x)

module Connecting {A B : Pointed₀} (f : A →∙ B) where
  module C (d : ℕ) = LES.Sequence f ℤ/2 d

  Sq-connecting : (d i : ℕ) (x : coHomRed d ℤ/2 A)
    → SqRed⁺ (suc d) i (C.connecting d .fst x)
      ≡ C.connecting (d + i) .fst (SqRed⁺ d i x)
  Sq-connecting d i x =
    sym (SqRed⁺-natural (suc d) i (connecting∙ (f .fst))
      (standard-suspension d .fst x))
    ∙ cong (coHomFun∙ (suc (d + i)) (connecting∙ (f .fst)))
      (SqRed⁺-standard-suspension d i x)

  Sq-connecting-hom : (d i : ℕ)
    → compGroupHom (C.connecting d) (SqRed⁺Hom (suc d) i)
      ≡ compGroupHom (SqRed⁺Hom d i) (C.connecting (d + i))
  Sq-connecting-hom d i = GroupHom≡ (funExt (Sq-connecting d i))

module Layers {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) where
  module D (d : ℕ) = LC.Differential f g ℤ/2 d
  module Boundary = Connecting g
  module F = PointedArrow f

  Sq-layer-differential : (d i : ℕ) (x : coHomRed d ℤ/2 F.Cofiber)
    → SqRed⁺ (suc d) i (D.differential d .fst x)
      ≡ D.differential (d + i) .fst (SqRed⁺ d i x)
  Sq-layer-differential d i x =
    Boundary.Sq-connecting d i (coHomFun∙ d F.quotient x)
    ∙ cong (D.L.connecting (d + i) .fst)
      (sym (SqRed⁺-natural d i F.quotient x))

  Sq-layer-differential-hom : (d i : ℕ)
    → compGroupHom (D.differential d) (SqRed⁺Hom (suc d) i)
      ≡ compGroupHom (SqRed⁺Hom d i) (D.differential (d + i))
  Sq-layer-differential-hom d i = GroupHom≡ (funExt (Sq-layer-differential d i))
