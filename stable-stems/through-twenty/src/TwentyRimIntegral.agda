{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRimIntegral where

-- Stabilization on S¹⁷ is invertible. Suspending its inverse gives
-- a specified section on S¹⁸. The complementary C₁₂ is W₁₈ν.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module CyclicBoundaryChart where
  -- Exactness and the order of the invisible subgroup suffice to
  -- parametrize the kernel, with the original boundary as generator.
  open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (Period)
  import CyclicQuotient

  module At {F A B : Group₀} (d : GroupHom F A) (p : GroupHom A B)
    (k r n : ℕ) (size : (suc r) · suc (suc k) ≡ suc n)
    (e : GroupEquiv (ℤGroup/ suc n) F)
    (zero : (x : fst F) → isInKer p (fst d x))
    (cover : (x : fst A) → isInKer p x → isInIm d x)
    (bound : (x : fst A) → isInKer p x → Period (suc (suc k)) A x)
    (invisible : (v : fst F) → isInKer d v → Period (suc r) F v) where

    private
      m = suc (suc k)
      f : GroupHom F (kerGroup p)
      fst f x = fst d x , zero x
      snd f = makeIsGroupHom (λ x y → kerGroup≡ p (IsGroupHom.pres· (snd d) x y))

      abstract
        onto : isSurjective f
        onto (x , q) = T.map (λ { (v , t) → v , kerGroup≡ p t }) (cover x q)

        period : (v : fst F) → isInKer f (pos m ℤ[ F ]· v)
        period v = kerGroup≡ p (homPresℤ· d v (pos m) ∙ bound _ (zero v))

      module Q = CyclicQuotient.By k r n (·-comm m (suc r) ∙ size) e f onto period
        (λ v t → T.∣ Chart.divide n F e r m size v (invisible v (cong fst t)) ∣₁)

    chart : GroupEquiv (ℤGroup/ suc (suc k)) (kerGroup p)
    chart = Q.chart

    marked : fst (fst (fst chart) fone) ≡ fst d (Chart.generator n F e)
    marked = cong fst Q.marked

private module SplitAxisSection where
  -- A map i : D → A that becomes an isomorphism after p : A → B
  -- supplies a section. A kernel chart then splits A without
  -- choosing a generator of B.
  open import Cubical.Foundations.Equiv using (secEq; retEq)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import StemSeven.TorsionTransfer using (Comm)
  open import SplitAxis using (module At)
  open IsGroupHom

  module Along {D A B X : Group₀} (c : Comm A)
    (i : GroupHom D A) (p : GroupHom A B) (e : GroupEquiv D B)
    (reads : (x : fst D) → fst p (fst i x) ≡ fst (fst e) x)
    (a : GroupEquiv X (kerGroup p)) where
    private
      module U = GroupStr (snd A)
      module V = GroupStr (snd X)
      inc : GroupHom (kerGroup p) A
      inc = fst , makeIsGroupHom (λ _ _ → refl)
      q = GroupEquiv→GroupHom (invGroupEquiv e)
      s = compGroupHom q i

      abstract
        section : (x : fst B) → fst p (fst s x) ≡ x
        section x = reads (fst q x) ∙ secEq (fst e) x

    module Across {Y : Group₀} (b : GroupEquiv Y B) where
      open At c inc p s (λ _ → kerGroup≡ p) snd
        (λ x t → T.∣ (x , t) , refl ∣₁) section a b public using (chart; kernel; projects)
      abstract
        origin : (y : fst Y) → fst (fst chart) (V.1g , y) ≡ fst s (fst (fst b) y)
        origin y = cong (U._· fst s (fst (fst b) y)) (cong fst (pres1 (snd a))) ∙ U.·IdL _

    open Across (idGroupEquiv {G = B}) public using (chart; kernel; projects)
    abstract
      source : (x : fst D) → fst (fst chart) (V.1g , fst (fst e) x) ≡ fst i x
      source x = Across.origin idGroupEquiv (fst (fst e) x) ∙ cong (fst i) (retEq (fst e) x)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import ChosenCharts using (C; _⊕_)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import ThreeByThree using (Period)
open import TwentyRimDouble using (A₁₈; E₁₇; H₁₈; module D₁₈; wν)
open import TwentyRimColumn using (d; c; joint; all; kernel; mark; module Boundary)
open import TwentyUpperParity using (Stable; from-eighteen; before; stable)

open import TwentyFifteenIntegral using (seventeen-equiv)
open IsGroupHom

Model = C 12 ⊕ C 24
p = from-eighteen

private
  module K = CyclicBoundaryChart.At d p 10 1 23 refl (third-stem 30)
    (λ x → cong (fst stable) (D₁₈.killed x) ∙ pres1 (snd stable))
    (λ x t → kernel x (before x t)) (λ x t → all x (before x t)) Boundary.two

abstract
  marked : fst (fst (fst K.chart) fone) ≡ wν
  marked = K.marked ∙ mark

module Section = SplitAxisSection.Along c E₁₇ p seventeen-equiv (λ _ → refl) K.chart
open Section public using (source)

splitting : GroupEquiv (C 12 ⊕ Stable) A₁₈
splitting = Section.chart

module With (e : GroupEquiv (C 24) Stable) where
  private module A = Chart 23 Stable e

  abstract
    exponent : (x : fst A₁₈) → Period 24 A₁₈ x
    exponent x = joint _ (before _ (homPresℤ· p x (pos 24) ∙ A.period _))
      (homPresℤ· H₁₈ x (pos 24) ∙ Boundary.C.period _)

  module L = Section.Across e
  open L public using (chart; projects; origin)

  abstract
    first : fst (fst chart) (fone , fzero) ≡ wν
    first = L.kernel fone ∙ marked
