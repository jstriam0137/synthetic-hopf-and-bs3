{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FinitePositiveDegreeProfiles where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤SumRight; ≤-trans)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isDecProp→isFinSet; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet→)
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
open import Cubical.Data.Sigma using (Σ-syntax; Σ≡Prop)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.MayTensorWeight as W

bound : ∀ n f (i : F.Fin n) → f i ≤ W.sumFin n f
bound (suc n) f F.zero = ≤SumLeft
bound (suc n) f (F.suc i) = ≤-trans (bound n (λ j → f (F.suc j)) i) ≤SumRight
module At (n d : ℕ) where
  Profile = Σ[ q ∈ (F.Fin n → ℕ) ] W.sumFin n (λ i → suc (q i)) ≡ d
  Bounded = Σ[ q ∈ (F.Fin n → F.Fin d) ] W.sumFin n (λ i → suc (F.toℕ (q i))) ≡ d
  private
    component-bound : ∀ (q : Profile) i → suc (q .fst i) ≤ d
    component-bound (q , eq) i = subst (suc (q i) ≤_) eq (bound n (λ s → suc (q s)) i)
    pack : Profile → F.Fin n → F.Fin d
    pack q i = FP.fromℕ' d (q .fst i) (component-bound q i)
    value : ∀ q i → F.toℕ (pack q i) ≡ q .fst i
    value q i = FP.toFromId' d (q .fst i) (component-bound q i)
    unpack : Bounded → Profile
    unpack (q , deg) = (λ i → F.toℕ (q i)) , deg
    wrap : Profile → Bounded
    wrap q = pack q , W.sumFin-cong n _ _ (λ i → cong suc (value q i)) ∙ q .snd
    iso′ : Iso Bounded Profile
    iso′ = iso unpack wrap (λ q → Σ≡Prop (λ _ → isSetℕ _ _) (funExt (value q)))
      (λ q → Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ i → FP.inj-toℕ (value (unpack q) i)))
  finite : isFinSet Profile
  finite = EquivPresIsFinSet (isoToEquiv iso′) (isFinSetΣ
    (_ , isFinSet→ (_ , isFinSetFinData {n}) (_ , isFinSetFinData {d}))
    (λ q → _ , isDecProp→isFinSet (isSetℕ _ _) (discreteℕ _ _)))
