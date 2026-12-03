{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.MappingStableExactCouple where

-- The actual stable exact couple.  Its inclusion raises coefficient and
-- Whitehead degrees through the proved delooping equivalence; it is not
-- a postulated stable operation. Exactness is transported from the actual
-- homotopy LES, retaining all three independent indices.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πIso)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)
import HopfInvariantOne.Serre.MappingTower as Mapping
import HopfInvariantOne.Serre.MappingTowerLoops as TowerLoops
open import HopfInvariantOne.Serre.StableExactCouple using (Couple)

module Raise {ℓ : Level} {A B : Pointed ℓ} (e : A ≃∙ Ω B) (t : ℕ) where

  equivalence : AbGroupEquiv (πAb t A) (πAb (suc t) B)
  equivalence = compGroupEquiv (πIso e (suc t)) (homotopy-loop-shift-one t B)

  hom : AbGroupHom (πAb t A) (πAb (suc t) B)
  hom = GroupEquiv→GroupHom equivalence

  reflects-zero : (x : πAb t A .fst)
    → hom .fst x ≡ AbGroupStr.0g (πAb (suc t) B .snd)
    → x ≡ AbGroupStr.0g (πAb t A .snd)
  reflects-zero x p = sym (retEq (equivalence .fst) x)
    ∙ cong (invEq (equivalence .fst)) (p ∙ sym (IsGroupHom.pres1 (hom .snd)))
    ∙ retEq (equivalence .fst) _

abstract
  raise-square : {ℓ : Level} {A₀ A₁ B₀ B₁ : Pointed ℓ}
    (f : A₁ →∙ A₀) (g : B₁ →∙ B₀)
    (e₁ : A₁ ≃∙ Ω B₁) (e₀ : A₀ ≃∙ Ω B₀)
    → Ω→ g ∘∙ ≃∙map e₁ ≡ ≃∙map e₀ ∘∙ f
    → (t : ℕ) (x : πAb t A₁ .fst)
    → πAbMap (suc t) g .fst (Raise.hom e₁ t .fst x)
      ≡ Raise.hom e₀ t .fst (πAbMap t f .fst x)
  raise-square f g e₁ e₀ square t x =
    sym (loop-shift-natural-point t g (πAbMap t (≃∙map e₁) .fst x))
    ∙ cong (homotopy-loop-shift-one t _ .fst .fst)
      (sym (πAbMap-square t f (Ω→ g) (≃∙map e₁) (≃∙map e₀) (sym square) x))

module Construction {ℓB ℓF ℓG : Level} (B : Type ℓB)
  (F : B → Type ℓF) (G : AbGroup ℓG) where

  module Tower (N : ℕ) = Mapping.Construction B F G N
  module Sequence (N q : ℕ) = FiberLES (Tower.step N q)
  module Loops (N : ℕ) = TowerLoops.Construction B F G N
  module Shift (N q t : ℕ) = Raise (Loops.stage-delooping N q) t

  absolute-shift : (N q t : ℕ)
    → AbGroupEquiv (πAb t (Tower.Stage N q)) (πAb (suc t) (Tower.Stage (suc N) (suc q)))
  absolute-shift N q t = Shift.equivalence N q t

  abstract
    step-shift-square : (N q t : ℕ) (x : πAb t (Tower.Stage N (suc q)) .fst)
      → Sequence.forward (suc N) (suc q) (suc t) .fst (Shift.hom N (suc q) t .fst x)
        ≡ Shift.hom N q t .fst (Sequence.forward N q t .fst x)
    step-shift-square N q t = raise-square
      {A₀ = Tower.Stage N q} {A₁ = Tower.Stage N (suc q)}
      {B₀ = Tower.Stage (suc N) (suc q)} {B₁ = Tower.Stage (suc N) (suc (suc q))}
      (Tower.step N q) (Tower.step (suc N) (suc q))
      (Loops.stage-delooping N (suc q)) (Loops.stage-delooping N q)
      (Loops.step-square N q) t

  stable-inclusion : (N q t : ℕ)
    → AbGroupHom (πAb t (Tower.Layer N q))
      (πAb (suc t) (Tower.Stage (suc N) (suc (suc q))))
  stable-inclusion N q t = compGroupHom (Sequence.projection N q t) (Shift.hom N (suc q) t)

  inclusion-after-connecting : (N q t : ℕ) (x : πAb (suc t) (Tower.Stage N q) .fst)
    → stable-inclusion N q t .fst (Sequence.boundary N q t .fst x)
      ≡ AbGroupStr.0g (πAb (suc t) (Tower.Stage (suc N) (suc (suc q))) .snd)
  inclusion-after-connecting N q t x =
    cong (Shift.hom N (suc q) t .fst) (Sequence.projection-boundary-zero N q t x)
    ∙ IsGroupHom.pres1 (Shift.hom N (suc q) t .snd)

  step-after-inclusion : (N q t : ℕ) (x : πAb t (Tower.Layer N q) .fst)
    → Sequence.forward (suc N) (suc q) (suc t) .fst (stable-inclusion N q t .fst x)
      ≡ AbGroupStr.0g (πAb (suc t) (Tower.Stage (suc N) (suc q)) .snd)
  step-after-inclusion N q t x = step-shift-square N q t (Sequence.projection N q t .fst x)
    ∙ cong (Shift.hom N q t .fst) (Sequence.forward-projection-zero N q t x)
    ∙ IsGroupHom.pres1 (Shift.hom N q t .snd)

  exact-inclusion : (N q t : ℕ) (x : πAb t (Tower.Layer N q) .fst)
    → isInKer (stable-inclusion N q t) x → isInIm (Sequence.boundary N q t) x
  exact-inclusion N q t x p = Sequence.kernel-projection N q t x
    (Shift.reflects-zero N (suc q) t (Sequence.projection N q t .fst x) p)

  exact-step : (N q t : ℕ) (x : πAb (suc t) (Tower.Stage (suc N) (suc (suc q))) .fst)
    → isInKer (Sequence.forward (suc N) (suc q) (suc t)) x
    → isInIm (stable-inclusion N q t) x
  exact-step N q t x killed = PT.map
    (λ { (z , p) → z , cong (Shift.hom N (suc q) t .fst) p ∙ secEq e x })
    (Sequence.kernel-forward N q t y
      (Shift.reflects-zero N q t (Sequence.forward N q t .fst y)
        (sym (step-shift-square N q t y)
          ∙ cong (Sequence.forward (suc N) (suc q) (suc t) .fst) (secEq e x) ∙ killed)))
    where
    e = Shift.equivalence N (suc q) t .fst
    y = invEq e x

  actual-couple : Couple 0 (ℓ-max ℓB (ℓ-max ℓF ℓG))
  actual-couple .Couple.Absolute N q t = πAb (suc t) (Tower.Stage N q)
  actual-couple .Couple.Layer N q t = πAb t (Tower.Layer N q)
  actual-couple .Couple.step N q t = Sequence.forward N q (suc t)
  actual-couple .Couple.connecting N q t = Sequence.boundary N q t
  actual-couple .Couple.inclusion N q t = stable-inclusion N q t
  actual-couple .Couple.connecting-after-step N q t = Sequence.boundary-forward-zero N q t
  actual-couple .Couple.inclusion-after-connecting = inclusion-after-connecting
  actual-couple .Couple.step-after-inclusion = step-after-inclusion
  actual-couple .Couple.exact-connecting N q t = Sequence.kernel-boundary N q t
  actual-couple .Couple.exact-inclusion = exact-inclusion
  actual-couple .Couple.exact-step = exact-step

  module Pages = HopfInvariantOne.Serre.StableExactCouple.Construction actual-couple
  open Pages public using (differential; differential-squared-zero; complex; NextLayer)
