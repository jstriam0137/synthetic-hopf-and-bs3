{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ComponentEvaluation where

-- A map of two-element sets is an equivalence when it attains
-- two different values. The enumerations need only exist locally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq; secEq; retEq; rCancelIsEquiv)
open import Cubical.Foundations.Equiv using (isPropIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.BoundExhaustion using (finite-equivalence)

private
  module Pair {X : Type₀} (x y : X) where
    list : Fin 2 → X
    list (0 , _) = x
    list (1 , _) = y
    list (suc (suc _) , p) = Empty.rec p

    inject : ¬ (x ≡ y) → {i j : Fin 2} → list i ≡ list j → i ≡ j
    inject d {0 , _} {0 , _} p = refl
    inject d {0 , _} {1 , _} p = Empty.rec (d p)
    inject d {1 , _} {0 , _} p = Empty.rec (d (sym p))
    inject d {1 , _} {1 , _} p = refl
    inject d {suc (suc _) , z} p = Empty.rec z
    inject d {i} {suc (suc _) , z} p = Empty.rec z

opaque
  doubleton : {X Y : Type₀} → isSet X → isSet Y → T.∥ Fin 2 ≃ X ∥₁ → T.∥ Fin 2 ≃ Y ∥₁ →
    (f : X → Y) (x y : X) → ¬ (f x ≡ f y) → isEquiv f
  doubleton sx sy a b f x y d = T.rec2 (isPropIsEquiv _) (λ e k →
    rCancelIsEquiv f L.list
      (finite-equivalence sy (equivalence-bound k (fin-bound 2)) (λ i → f (L.list i))
        (λ {i} {j} p → M.inject d {i} {j} (sym (eq i) ∙ p ∙ eq j)))
      (finite-equivalence sx (equivalence-bound e (fin-bound 2)) L.list
        (λ {i} {j} → L.inject (λ p → d (cong f p)) {i} {j}))) a b
    where
    module L = Pair x y
    module M = Pair (f x) (f y)
    eq : (i : Fin 2) → f (L.list i) ≡ M.list i
    eq (0 , _) = refl
    eq (1 , _) = refl
    eq (suc (suc _) , p) = Empty.rec p

-- If all presentations are merely equal, a fibrewise equivalence on
-- components with a fixed set also classifies the total components.
module Family {X D : Type₀} (Y : X → Type₀) (setD : isSet D)
  (read : (x : X) → ST.∥ Y x ∥₂ → D) (bij : (x : X) → isEquiv (read x))
  (exists : T.∥ X ∥₁) (connected : (x y : X) → T.∥ x ≡ y ∥₁) where

  Total = ST.∥ Σ X Y ∥₂
  value : Total → D
  value = ST.rec setD λ { (x , u) → read x ∣ u ∣₂ }

  private
    into : (x : X) → ST.∥ Y x ∥₂ → Total
    into x = ST.map (x ,_)
    computes : (x : X) (v : ST.∥ Y x ∥₂) → value (into x v) ≡ read x v
    computes x = ST.elim (λ _ → isProp→isSet (setD _ _)) λ _ → refl

    same : (x : X) (u v : Y x) → read x ∣ u ∣₂ ≡ read x ∣ v ∣₂ → ∣ x , u ∣₂ ≡ ∣ x , v ∣₂
    same x u v p = cong (into x) (sym (retEq e ∣ u ∣₂) ∙ cong (invEq e) p ∙ retEq e ∣ v ∣₂)
      where e = read x , bij x

    inject : (s t : Total) → value s ≡ value t → s ≡ t
    inject = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ { (x , u) (y , v) → T.rec (isPropΠ λ _ → ST.squash₂ _ _)
        (λ p → J (λ y _ → (v : Y y) → read x ∣ u ∣₂ ≡ read y ∣ v ∣₂ →
          ∣ x , u ∣₂ ≡ ∣ y , v ∣₂) (same x u) p v) (connected x y) }

  equivalence : Total ≃ D
  equivalence = value , isEmbedding×isSurjection→isEquiv
    (injEmbedding setD (λ {s} {t} → inject s t) , λ z → T.map
      (λ x → let e = read x , bij x ; v = invEq e z in
        into x v , computes x v ∙ secEq e z) exists)
