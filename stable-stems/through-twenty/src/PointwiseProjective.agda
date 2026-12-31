{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseProjective where

open import Cubical.Data.Unit using (tt)

-- Odd squares of the suspended projective monomial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
open import SuspendedProjectiveClass using (suspend-null)
open import TowerProbeBase using (module I; B; cube; u; a; formula)
open TowerProbeBase.Suspension using (w)
open import PointwiseEven using (Odd; Even; integral; product)

private
  abstract
    base : (z : typ B) → Even 8 (fst u z)
    base (x , y) = product 6 2 (fst cube x) (fst I.s y)
      (product 2 4 (fst I.s x) _ (integral x) (product 2 2 _ _ (integral x) (integral x))) (integral y)

    suspensions : (k i : ℕ) → Odd i → Sq⁺∙ (k + 8) i ∘∙ w k ≡ const∙ _ _
    suspensions zero i h = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ z → base z i h)
    suspensions (suc k) i h = Sq⁺-cup-suspend (k + 8) i (w k)
      ∙ suspend-null ((k + 8) + i) (suspensions k i h)

abstract
  odd : (i : ℕ) → Odd i → Sq⁺∙ 51 i ∘∙ a ≡ const∙ _ _
  odd i p = cong (Sq⁺∙ 51 i ∘∙_) formula ∙ suspensions 43 i p
  third : Sq⁺∙ 51 3 ∘∙ a ≡ const∙ _ _
  third = odd 3 tt
  seventh : Sq⁺∙ 51 7 ∘∙ a ≡ const∙ _ _
  seventh = odd 7 tt
