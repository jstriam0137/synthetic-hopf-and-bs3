{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonRetract where

-- Transfer the low ranks and relation character along projection
-- to the first three columns.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import AdamsTerms using (H)
open import ProbeCharacter using (χ)
open import ProbeComparisonColumns using (j)
open import ProbeComparisonRanks using (Line)
open import TowerProbeComparison using (X; Y; q)
open import ProbeSecondaryClass using (top)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import ProbeCalibratedSpace as C
import ProbeCalibratedBasis as A
import ProbeBeforeSeven as Pre
import Cubical.HITs.SetTruncation as ST
open IsGroupHom

pull : {A B : Pointed₀} (d : ℕ) → A →∙ B → AbGroupHom (H B d) (H A d)
pull = coHomHom∙ {G = ℤ/2}

skip : Y →∙ A.Y
skip = (λ y → fst y , fst (snd y) , fst (snd (snd y))) , refl
pad : A.Y →∙ Y
pad = (λ y → fst y , fst (snd y) , snd (snd y) , pt TowerProbeComparison.High) , refl

private module F (d : ℕ) = Exact.Functor ℤ/2 d

abstract
  retract : (d : ℕ) (u : fst (H A.Y d)) → coHomFun∙ d pad (coHomFun∙ d skip u) ≡ u
  retract d u = F.compose d pad skip u ∙ F.homotopy d (skip ∘∙ pad) (idfun∙ A.Y) (λ _ → refl) u
    ∙ F.identity d A.Y u

module Using (a : C.Integral) where
  private module U = C.Using a using (original; q)
  abstract
    reads : (d : ℕ) (u : fst (H A.Y d)) → coHomFun∙ d q (coHomFun∙ d skip u) ≡ coHomFun∙ d U.q u
    reads d u = F.compose d q skip u ∙ F.homotopy d (skip ∘∙ q) Pre.q (λ _ → refl) u
      ∙ T.rec (ST.squash₂ _ _) (λ e → cong (λ z → coHomFun∙ d z u) (sym e)) U.original

    mono : isInjective (pull 53 q) → isInjective (pull 53 U.q)
    mono e u p = sym (retract 53 u)
      ∙ cong (coHomFun∙ 53 pad) (e _ (reads 53 u ∙ p)) ∙ pres1 (snd (pull 53 pad))

    line : ((x : fst (H Y 54)) → coHomFun∙ 54 q x ≡ 0ₕ∙ 54 → Line (coHomFun∙ 54 j top) x) →
      (u : fst (H A.Y 54)) → coHomFun∙ 54 U.q u ≡ 0ₕ∙ 54 → Line (coHomFun∙ 54 A.q₃ top) u
    line e u p = T.map (λ
      { (inl z) → inl (sym (retract 54 u) ∙ cong (coHomFun∙ 54 pad) z ∙ pres1 (snd (pull 54 pad)))
      ; (inr z) → inr (sym (retract 54 u) ∙ cong (coHomFun∙ 54 pad) z
        ∙ F.compose 54 pad j top ∙ F.homotopy 54 (j ∘∙ pad) A.q₃ (λ _ → refl) top) })
      (e _ (reads 54 u ∙ p))

    target : {test : χ X} → ((x : fst (H Y 59)) → fst test (coHomFun∙ 59 q x) ≡ false) →
      (u : fst (H A.Y 59)) → fst test (coHomFun∙ 59 U.q u) ≡ false
    target {test} e u = cong (fst test) (sym (reads 59 u)) ∙ e (coHomFun∙ 59 skip u)
