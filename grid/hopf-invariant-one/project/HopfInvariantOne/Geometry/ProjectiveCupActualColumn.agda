{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveCupActualColumn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPi)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as B
import HopfInvariantOne.Geometry.ProjectiveCupDiagonal as Diag
open import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy using (action)
open PlusBis
module M = Diag.M
raw : (p q : ℕ) → EM ℤ/2 p → RP.X → EM ℤ/2 (p +' q)
raw p q a y = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = p} {m = q} a (B.rep q y)
private
  canonical : (p q : ℕ) (f : EM∙ ℤ/2 p →∙ M.Mapping (p +' q)) → ((a : EM ℤ/2 p) (y : RP.X) → f .fst a y ≡ raw p q a y)
    → isEquiv (action p f)
  canonical p (suc m) f e = subst (λ h → isEquiv (action p h))
    (→∙Homogeneous≡ (isHomogeneousPi λ _ → isHomogeneousEM (p +' suc m)) (funExt λ a → funExt λ y → sym (e a y)))
    (Diag.Positive.diagonal m p)
  canonical zero zero f e = subst (λ h → isEquiv (action 0 h))
    (→∙Homogeneous≡ (isHomogeneousPi λ _ → isHomogeneousEM {G = ℤ/2} 0) (funExt λ a → funExt λ y →
      sym (e a y ∙ Cup.⌣ₖ-1ₖ {G'' = ℤ/2Ring} 0 a ∙ cong (λ v → subst (EM ℤ/2) v a) (isSetℕ 0 0 _ refl) ∙ transportRefl a)))
    (Diag.Scalar.diagonal 0)
  canonical (suc p) zero f e = subst (λ h → isEquiv (action (suc p) h))
    (→∙Homogeneous≡ (isHomogeneousPi λ _ → isHomogeneousEM (suc p)) (funExt λ a → funExt λ y →
      sym (e a y ∙ Cup.⌣ₖ-1ₖ {G'' = ℤ/2Ring} (suc p) a ∙ cong (λ v → subst (EM ℤ/2) v a) (isSetℕ (suc p) (suc p) _ refl) ∙ transportRefl a)))
    (Diag.Scalar.diagonal (suc p))

actual : (p q : ℕ) {d : ℕ} (degree : p +' q ≡ d) (f : EM∙ ℤ/2 p →∙ M.Mapping d)
  → ((a : EM ℤ/2 p) (y : RP.X) → f .fst a y ≡ subst (EM ℤ/2) degree (raw p q a y)) → isEquiv (action p f)
actual p q = J (λ d degree → (f : EM∙ ℤ/2 p →∙ M.Mapping d) → ((a : EM ℤ/2 p) (y : RP.X) →
    f .fst a y ≡ subst (EM ℤ/2) degree (raw p q a y)) → isEquiv (action p f))
  (λ f e → canonical p q f (λ a y → e a y ∙ transportRefl (raw p q a y)))
