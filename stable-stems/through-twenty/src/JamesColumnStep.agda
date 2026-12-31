{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesColumnStep where

-- A cubic boundary detected by a lost class, now for an arbitrary
-- cofibre base. The Blakers–Massey comparison gives injectivity on
-- the bottom group directly, so no finite-height hypothesis enters.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInjective; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupHom; compGroupEquiv;
  GroupIso→GroupEquiv; invGroupIso)
import Cubical.Algebra.Group.ZAction
open import StemSeven.TorsionTransfer using (Inverse)
open import ThreeByThree using (send; Period; Reflects)
open import ChosenCharts using (C)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides; module By)
import CubicBoundaryTransfer as B
import JamesPrimeStep
open IsGroupHom

module At (r l : ℕ) where
  open JamesPrimeStep.At r l public hiding (module Over)

  module Over (Y : Pointed₀) (h : Ω M.Y →∙ Y) where
    module F = π'LES h
    δ = F.B→fib n
    A = π'Gr n F.fib
    module ByMap (j : M.stage →∙ F.fib)
      (same : (k : ℕ) (x : fst (π'Gr k M.stage)) → fst (F.fib→A k) (fst (π'∘∙Hom k j) x)
        ≡ fst (π'∘∙Hom k M.read) x) where
      bottom = π'∘∙Hom n j
      top = π'∘∙Hom (suc n) j

      module Lost (z : fst D) (t : Period 3 D z) (nz : ¬ (z ≡ 1π' n))
          (lost : isInKer E² z) (detect : Reflects 3 low)
          (mono : isInjective bottom) where
        u = fst bottom (fst low z)
        abstract
          order : Period 3 A u
          order = send {n = 3} bottom _ (send {n = 3} low z t)

          survives : ¬ (u ≡ 1π' (suc n))
          survives e = nz (detect z t (mono _ e))

          hit : isInIm δ u
          hit = F.Ker-fib→A⊂Im-B→fib n u (same n _ ∙
            isoFunInjective (fst L.adj) _ _ (L.realize-bottom (fst first z)
              ∙ lost ∙ sym (pres1 (snd L.adj))))

          reflect : (a b : ℕ) → suc a ≡ b · 3 → Inverse 3 b →
            GroupEquiv (C (suc a)) (π'Gr (suc n) Y) → Reflects 3 δ
          reflect a b p i e = B.Cyclic.reflect δ a b p i e u order survives hit

      private
        module T₀ = B.Exact (π'-comm n {A = F.fib})
          (F.B→fib (suc n)) (F.fib→A (suc n)) (F.A→B (suc n)) δ
          (F.Ker-fib→A⊂Im-B→fib (suc n)) (F.Ker-A→B⊂Im-fib→A (suc n))
          (F.Im-fib→A⊂Ker-A→B (suc n)) (F.Im-A→B⊂Ker-B→fib n)
        module R = By 3

      abstract
        square : (m : ℕ) → Inverse m 3 →
          Killed m (π'Gr (suc (suc n)) Y) →
          Reflects 3 δ → Divides 3 high → Divides 3 top → Divides 3 step
        square m inv kill inject entrance lift = R.identify (compGroupHom high H.realize) step
          (λ x → H.realize-bottom (fst next x)) (R.compose high H.realize entrance
          (R.compose (π'∘∙Hom (suc n) M.read) (GroupIso→GroupHom H.adj) (R.identify
            (compGroupHom top (F.fib→A (suc n))) (π'∘∙Hom (suc n) M.read) (same (suc n))
              (R.compose top (F.fib→A (suc n)) lift (T₀.divide m inv kill inject)))
            (R.equivalence (GroupIso→GroupEquiv H.adj))))
