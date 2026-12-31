{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenDescent where

-- The ν³ column dies under W₁₀. Scalar naturality forces H₁₀
-- to kill the whole W₁₀ column, including the μ line.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import MuProduct using (Nine; ν³; cube-axis)
open import MuClassification using (exists)
open import NineClassification using (stable; μ)
open import SplitKernel using (a₁)
open import ThreeByThree using (send; Period)
open import NineLetterFibre using (James; Agreement; extension; module L)
open import EighteenTenFibre using (A; B; module J; P; E₁₀)
open import EighteenTenLine using (module Line; action; up; z; cube; two)
open import EighteenNineBound using (E₉; c; X)
open import EighteenOctonionicCharts using () renaming (module Nine to Chart₉)
open import DyadicScale using (doubles)
open import OddSphereFiniteness using (module Odd)
open import KernelLabels using (restricted)
import EighteenNineBound as N
import HopfScalar
import NineKernel
import BinaryReach
open IsGroupHom

private
  u = fst up ν³
  e = fst (Stem.stabilize 9 8)
  s = fst (Stem.step 9 7)
  E = suspMapπ'Hom {A = S₊∙ 18} 26
  abstract
    lift-all : isSurjective E
    lift-all x = T.∣ invEq s x , secEq s x ∣₁

    live : ¬ (u ≡ 1π' 28)
    live p = T.rec Empty.isProp⊥ (λ k → fzero≠fone {k = 0}
      (cong fst (sym (retEq (fst (stable k)) _)
        ∙ cong (invEq (fst (stable k))) (pres1 (snd (stable k)) ∙ sym q ∙ sym (cube-axis k))
        ∙ retEq (fst (stable k)) a₁))) exists
      where
      q : ν³ ≡ 1π' 20
      q = sym (retEq e ν³) ∙ cong (invEq e) (p ∙ sym (pres1 (snd up))) ∙ retEq e _

module With (h : James) where
  private
    module Tst = HopfScalar.At.With.Test (S₊∙ 9) 17 J.W.w h 26 u
      (lift-all u) live (two u) cube
  abstract
    zero : (x : fst B) → isInKer (L.H h 26) (fst P x)
    zero x = Tst.zero 26 x (lift-all x) (two x)

abstract
  order : Period 2 A z
  order = T.rec (ST.squash₂ _ _) (λ k → subst (Period 2 A) (sym (Line.computes k))
    (send {n = 2} P _ (two (fst up (μ k))))) exists

  killed : isInKer E₁₀ z
  killed = T.rec (ST.squash₂ _ _) (λ k → cong (fst E₁₀) (Line.computes k)
    ∙ NineKernel.James.Degree.killed 8 26 (fst up (μ k))) exists

  lift : isInIm E₉ z
  lift = T.rec T.squash₁ (λ { (h , p) → N.On.Exact.exact h p z
    (T.rec (ST.squash₂ _ _) (λ k → cong (fst (L.H h 26)) (Line.computes k)
      ∙ With.zero h (fst up (μ k))) exists) }) extension

  lifted : isInIm (restricted c E₉ 3) z
  lifted = T.map (λ { (x , q , r , t) →
    (x , Chart₉.exponent (x , T.∣ r , doubles X r x ∙ t ∣₁)) , q })
    (BinaryReach.lift c E₉ 1 z order lift (Odd.bounded 3 17))
