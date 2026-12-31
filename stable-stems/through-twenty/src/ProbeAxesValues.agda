{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeAxesValues where

-- The high columns on the three factors. Only the degree-51
-- mod-two factor contributes to m on the measuring cycles.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeAxes where
  -- Restriction to one factor at a time. The equation space retains
  -- the integral choice, but all readings use its mod-two reduction.
  open IsGroupHom

  open import TowerProbeEquations using (module I; module C; module From)
  open import ProbeTargetCover using (g; t; h)
  open import TowerProbe using (G; x; v; w)
  open import ProbeFibreProjection using (reads; reads-eighth)
  import ProjectiveAxisClasses

  module Ax (X : Pointed₀) (i : X →∙ G) where
    module A (n : ℕ) = AbGroupStr (snd (H X n))
    pull : (d : ℕ) → fst (H G d) → fst (H X d)
    pull d = coHomFun∙ d i
    module J′ = ProjectiveAxisClasses.At X (pull 51 ∣ x ∣₂) (pull 51 ∣ v ∣₂) (pull 61 ∣ w ∣₂)
      using (eighth; h; m)

    abstract
      base : pull 55 C.h ≡ J′.h
      base = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
      main : pull 60 C.m ≡ J′.m
      main = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)
      edge : pull 64 C.eighth ≡ J′.eighth
      edge = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)

    module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
      u = From.equations c ∘∙ i
      abstract
        primary : coHomFun∙ 55 u ∣ h ∣₂ ≡ J′.h
        primary = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
          ∙ cong (pull 55) e ∙ base
        upper : coHomFun∙ 64 u ∣ g ∣₂ ≡ J′.eighth
        upper = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)
          ∙ cong (pull 64) reads-eighth ∙ edge
        last : coHomFun∙ 64 u ∣ t ∣₂ ≡ SqRed⁺ 60 4 J′.m
        last = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)
          ∙ SqRed⁺-natural 60 4 i ∣ TowerProbeEquations.m ∣₂
          ∙ cong (SqRed⁺ 60 4) (cong (pull 60) reads ∙ main)

open IsGroupHom

open import TowerProbeEquations using (module I; module C; module From)
open import TowerProbe using (G; P; ip; iv; ir; a; x; v; w)
open ProbeAxes using (module Ax)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; lUnitₖ; _+ₖ_)
import ProjectiveAxisClasses as Axis
import TowerProbeLines

module Off (X : Pointed₀) (i : X →∙ G) (z : fst (H X 51))
    (p : coHomFun∙ 51 i ∣ x ∣₂ ≡ z)
    (q : coHomFun∙ 51 i ∣ v ∣₂ ≡ 0ₕ∙ 51)
    (r : coHomFun∙ 61 i ∣ w ∣₂ ≡ 0ₕ∙ 61) where
  module A = Ax X i
  module M = A.J′
  u = SqRed⁺ 54 6 (SqRed⁺ 51 3 z)
  private
    module D = AbGroupStr (snd (H X 60))
    module E = AbGroupStr (snd (H X 64))
  abstract
    base : M.h ≡ SqRed⁺ 51 4 z
    base = cong₂ (λ z v → Axis.At.h X z v (0ₕ∙ 61)) p q
      ∙ cong (λ z′ → AbGroupStr._+_ (snd (H X 55)) z′ (SqRed⁺ 51 4 z))
          (cong (SqRed⁺ 52 3) (pres1 (snd (SqRed⁺Hom {A = X} 51 1)))
            ∙ pres1 (snd (SqRed⁺Hom {A = X} 52 3)))
      ∙ AbGroupStr.+IdL (snd (H X 55)) _
    main : M.m ≡ u
    main = cong₂ (λ z v → Axis.At.m X z v (0ₕ∙ 61)) p q
      ∙ cong (λ y → SqRed⁺ 54 6 (SqRed⁺ 52 2 y) D.+ (u D.+ SqRed⁺ 52 8 y))
          (pres1 (snd (SqRed⁺Hom {A = X} 51 1)))
      ∙ cong₂ D._+_ (cong (SqRed⁺ 54 6) (pres1 (snd (SqRed⁺Hom {A = X} 52 2))) ∙ pres1 (snd (SqRed⁺Hom {A = X} 54 6)))
          (cong (u D.+_) (pres1 (snd (SqRed⁺Hom {A = X} 52 8))) ∙ D.+IdR u)
      ∙ D.+IdL u
    edge : M.eighth ≡ SqRed⁺ 60 4 u
    edge = cong (Axis.At.eighth X (A.pull 51 ∣ x ∣₂) (A.pull 51 ∣ v ∣₂)) r
      ∙ cong₂ (λ z v → Axis.At.eighth X z v (0ₕ∙ 61)) p q
      ∙ cong₂ E._+_ (cong (SqRed⁺ 62 2) (pres1 (snd (SqRed⁺Hom {A = X} 61 1))) ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 2)))
          (cong (SqRed⁺ 60 4 u E.+_)
            (cong (SqRed⁺ 56 8) (cong (SqRed⁺ 52 4) (pres1 (snd (SqRed⁺Hom {A = X} 51 1)))
              ∙ pres1 (snd (SqRed⁺Hom {A = X} 52 4))) ∙ pres1 (snd (SqRed⁺Hom {A = X} 56 8)))
            ∙ E.+IdR _)
      ∙ E.+IdL _

module On (X : Pointed₀) (i : X →∙ G) (z : fst (H X 51))
    (p : coHomFun∙ 51 i ∣ x ∣₂ ≡ 0ₕ∙ 51)
    (q : coHomFun∙ 51 i ∣ v ∣₂ ≡ z)
    (r : coHomFun∙ 61 i ∣ w ∣₂ ≡ SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 z))) where
  module A = Ax X i
  module M = A.J′
  module D = AbGroupStr (snd (H X 60))
  module E = AbGroupStr (snd (H X 64))
  y = SqRed⁺ 51 1 z
  λ₇ = SqRed⁺ 54 7 (SqRed⁺ 52 2 y)

  abstract
    clean : SqRed⁺ 54 6 (SqRed⁺ 51 3 (0ₕ∙ 51 {G = ℤ/2} {A = X})) ≡ 0ₕ∙ 60
    clean = cong (SqRed⁺ 54 6) (pres1 (snd (SqRed⁺Hom {A = X} 51 3))) ∙ pres1 (snd (SqRed⁺Hom {A = X} 54 6))
    base : M.h ≡ SqRed⁺ 52 3 y
    base = cong₂ (λ z v → Axis.At.h X z v (0ₕ∙ 61)) p q
      ∙ cong (AbGroupStr._+_ (snd (H X 55)) (SqRed⁺ 52 3 y)) (pres1 (snd (SqRed⁺Hom {A = X} 51 4)))
      ∙ AbGroupStr.+IdR (snd (H X 55)) _
    main : M.m ≡ SqRed⁺ 54 6 (SqRed⁺ 52 2 y) D.+ SqRed⁺ 52 8 y
    main = cong₂ (λ z v → Axis.At.m X z v (0ₕ∙ 61)) p q
      ∙ cong (SqRed⁺ 54 6 (SqRed⁺ 52 2 y) D.+_) (cong (D._+ SqRed⁺ 52 8 y) clean ∙ D.+IdL _)
    edge : M.eighth ≡ SqRed⁺ 62 2 (SqRed⁺ 61 1 λ₇) E.+ SqRed⁺ 56 8 (SqRed⁺ 52 4 y)
    edge = cong (Axis.At.eighth X (A.pull 51 ∣ x ∣₂) (A.pull 51 ∣ v ∣₂)) r
      ∙ cong₂ (λ z v → Axis.At.eighth X z v λ₇) p q
      ∙ cong (SqRed⁺ 62 2 (SqRed⁺ 61 1 λ₇) E.+_) (cong (E._+ SqRed⁺ 56 8 (SqRed⁺ 52 4 y))
          (cong (SqRed⁺ 60 4) clean ∙ pres1 (snd (SqRed⁺Hom {A = X} 60 4))) ∙ E.+IdL _)

open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)

u₄₈ = ∣ idfun∙ (K 48) ∣₂
u₅₁ = ∣ idfun∙ (K 51) ∣₂
private
  abstract
    xₚ : coHomFun∙ 51 ip ∣ x ∣₂ ≡ ∣ a ∣₂
    xₚ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51)
      (funExt λ y → cong (fst a y +ₖ_) (snd (Sq⁺∙ 48 3)) ∙ rUnitₖ 51 _))
    xᵣ : coHomFun∙ 51 ir ∣ x ∣₂ ≡ SqRed⁺ 48 3 u₄₈
    xᵣ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51)
      (funExt λ y → cong (_+ₖ fst (Sq⁺∙ 48 3) y) (snd a) ∙ lUnitₖ 51 _))
    xᵥ : coHomFun∙ 51 iv ∣ x ∣₂ ≡ 0ₕ∙ 51
    xᵥ = cong ∣_∣₂ (constantPointed≡ _ (funExt λ y → snd x))

    vₚ : coHomFun∙ 51 ip ∣ v ∣₂ ≡ 0ₕ∙ 51
    vₚ = cong ∣_∣₂ (constantPointed≡ _ refl)
    vᵣ : coHomFun∙ 51 ir ∣ v ∣₂ ≡ 0ₕ∙ 51
    vᵣ = cong ∣_∣₂ (constantPointed≡ _ refl)
    vᵥ : coHomFun∙ 51 iv ∣ v ∣₂ ≡ u₅₁
    vᵥ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

    wₚ : coHomFun∙ 61 ip ∣ w ∣₂ ≡ 0ₕ∙ 61
    wₚ = cong ∣_∣₂ (constantPointed≡ _ (funExt λ y → snd w))
    wᵣ : coHomFun∙ 61 ir ∣ w ∣₂ ≡ 0ₕ∙ 61
    wᵣ = cong ∣_∣₂ (constantPointed≡ _ (funExt λ y → snd w))
    wᵥ : coHomFun∙ 61 iv ∣ w ∣₂ ≡ SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u₅₁))
    wᵥ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl)

module Projective = Off P ip ∣ a ∣₂ xₚ vₚ wₚ
module Third = Off (K 48) ir (SqRed⁺ 48 3 u₄₈) xᵣ vᵣ wᵣ
module Second = On (K 51) iv u₅₁ xᵥ vᵥ wᵥ

abstract
  projective-zero : coHomFun∙ 60 ip C.m ≡ 0ₕ∙ 60
  projective-zero = Projective.A.main ∙ Projective.main
    ∙ cong (SqRed⁺ 54 6) (TowerProbeLines.gap54 (SqRed⁺ 51 3 ∣ a ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = P} 54 6))
