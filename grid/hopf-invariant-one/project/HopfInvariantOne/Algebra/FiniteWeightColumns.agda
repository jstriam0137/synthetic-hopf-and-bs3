{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteWeightColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Cubical.Data.FinData.Base as F
open PlusBis

module At (M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (d : ℕ) where
  Eligible = Σ[ m ∈ M ] weight m ≤ d
  Slice : ℕ → Type₀
  Slice h = Σ[ m ∈ M ] weight m ≡ h
  abstract
    enumeration : isFinOrd Eligible
    enumeration = isFinOrdΣ M finite _ λ m → DecProp→isFinOrd (((weight m ≤ d) , isProp≤) , (≤Dec (weight m) d))
  count = enumeration .fst
  abstract
    labels : F.Fin count ≃ Eligible
    labels = compEquiv FinData≃SumFin (invEquiv (enumeration .snd))
  mask : F.Fin count → M
  mask i = labels .fst i .fst
  left right : F.Fin count → ℕ
  right i = weight (mask i)
  left i = d ∸ right i
  degree : (i : F.Fin count) → left i +' right i ≡ d
  degree i = +'≡+ (left i) (right i) ∙ ≤-∸-+-cancel (labels .fst i .snd)
  module In (k : ℕ) (le : k ≤ d) where
    h = d ∸ k
    Label = Σ[ i ∈ F.Fin count ] k ≡ left i
    to-degree : (i : F.Fin count) → k ≡ left i → right i ≡ h
    to-degree i e = sym (∸+ (right i) k) ∙ cong (_∸ k) (cong (_+ right i) e ∙ ≤-∸-+-cancel (labels .fst i .snd))
    from-degree : (i : F.Fin count) → right i ≡ h → k ≡ left i
    from-degree i e = sym (+∸ k (right i)) ∙ cong (_∸ right i) (+-comm k (right i) ∙ cong (_+ k) e ∙ ≤-∸-+-cancel le)
    forward : Label → Slice h
    forward (i , e) = mask i , to-degree i e
    inside : Slice h → Eligible
    inside (m , e) = m , subst (_≤ d) (sym e) (∸-≤ d k)
    index : Slice h → F.Fin count
    index v = invEq labels (inside v)
    at-index : (v : Slice h) → mask (index v) ≡ v .fst
    at-index v = cong fst (secEq labels (inside v))
    back : Slice h → Label
    back v = index v , from-degree (index v) (cong weight (at-index v) ∙ v .snd)
    slice : Label ≃ Slice h
    slice = isoToEquiv (iso forward back (λ v → Σ≡Prop (λ _ → isSetℕ _ _) (at-index v))
      (λ v → Σ≡Prop (λ _ → isSetℕ _ _) (cong (invEq labels) (Σ≡Prop (λ _ → isProp≤) refl) ∙ retEq labels (v .fst))))
