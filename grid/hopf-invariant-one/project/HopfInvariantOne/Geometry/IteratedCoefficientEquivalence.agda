{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.IteratedCoefficientEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; isEquivΩ→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; EM→ΩEM+1∙)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map; raise)
import HopfInvariantOne.Serre.MappingCupDelooping as D
import HopfInvariantOne.Serre.EMCupLoop as Map

lift-equiv : {A B : Pointed₀} (p : ℕ) (f : A →∙ B) → isEquiv (f .fst) → isEquiv (lift-map p f .fst)
lift-equiv zero f e = e
lift-equiv (suc p) f e = lift-equiv p (Ω→ f) (isEquivΩ→ f e)

raise-equiv : (A : ℕ → Pointed₀) (u : (n : ℕ) → A n →∙ Ω (A (suc n)))
  (e : (n : ℕ) → isEquiv (u n .fst)) → (p : ℕ) → isEquiv (raise A u p .fst)
raise-equiv A u e zero = idEquiv _ .snd
raise-equiv A u e (suc p) = compEquiv (raise A u p .fst , raise-equiv A u e p)
  (lift-map p (u p) .fst , lift-equiv p (u p) (e p)) .snd

module At (Y : Type₀) (R : Ring ℓ-zero) where
  G = Ring→AbGroup R
  module M = Map.Construction Y R
  module H = D.Construction Y R

  pointwise : (p : ℕ) → isEquiv (M.delooping p .fst)
  pointwise p = subst (λ h → isEquiv (h .fst)) (H.delooping-agrees p) (H.P.mapping-delooping p .fst .snd)

  scalar : (p : ℕ) → isEquiv (raise (EM∙ G) (EM→ΩEM+1∙ {G = G}) p .fst)
  scalar = raise-equiv (EM∙ G) (EM→ΩEM+1∙ {G = G}) (λ n → EM≃ΩEM+1 {G = G} n .snd)

  functions : (p : ℕ) → isEquiv (raise M.Mapping M.delooping p .fst)
  functions = raise-equiv M.Mapping M.delooping pointwise
