{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleEM where

-- An invertible coefficient triple gives an invertible triple on all
-- Eilenberg–Mac Lane spaces and hence in cohomology in every degree.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; EM≃ΩEM+1; EM→ΩEM+1-hom; isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; cong₂+₁; cong₂+₂)

private
  promote : {X : Type₀} (c : isConnected 2 X) (x : X) (f : X → X) →
    isEquiv (cong {x = x} {y = x} f) → isEquiv f
  promote c x f e = isEmbedding×isSurjection→isEquiv (embedded , onto)
    where
    embedded : isEmbedding f
    embedded u v = Tr.rec (isPropIsEquiv _) (λ p → Tr.rec (isPropIsEquiv _)
      (λ q → subst2 (λ a b → isEquiv (cong {x = a} {y = b} f)) p q e)
      (fst (isConnectedPath 1 c x v))) (fst (isConnectedPath 1 c x u))
    onto : isSurjection f
    onto v = Tr.rec T.squash₁ (λ p → T.∣ x , p ∣₁) (fst (isConnectedPath 1 c (f x) v))

module On (A : AbGroup ℓ-zero) where
  triple : (n : ℕ) → EM A n → EM A n
  triple n x = _+ₖ_ {G = A} {n} x (_+ₖ_ {G = A} {n} x x)

  private
    step : (n : ℕ) (f : EM A (suc n) → EM A (suc n))
      (add : f (0ₖ (suc n)) ≡ 0ₖ (suc n))
      (p : (x : EM A n) → PathP (λ i → add i ≡ add i)
        (cong f (EM→ΩEM+1 n x)) (EM→ΩEM+1 n (triple n x)))
      → isEquiv (triple n) → isEquiv f
    step n f add p e = promote (isConnectedSubtr' n 2 (isConnectedEM {G' = A} (suc n))) (0ₖ {G = A} (suc n)) f
      (rCancelIsEquiv (cong f) (EM→ΩEM+1 {G = A} n)
        (transport (λ i → isEquiv {A = EM A n} {B = add (~ i) ≡ add (~ i)}
          (λ x → p x (~ i))) (snd (compEquiv (triple n , e) (EM≃ΩEM+1 {G = A} n))))
        (snd (EM≃ΩEM+1 {G = A} n)))

    law : (n : ℕ) (x : EM A n) →
      EM→ΩEM+1 n x ∙ (EM→ΩEM+1 n x ∙ EM→ΩEM+1 n x) ≡ EM→ΩEM+1 n (triple n x)
    law n x = cong (EM→ΩEM+1 n x ∙_) (sym (EM→ΩEM+1-hom n x x)) ∙ sym (EM→ΩEM+1-hom n x _)

    raise : (n : ℕ) → isEquiv (triple n) → isEquiv (triple (suc n))
    raise zero = step 0 (triple 1) refl (λ x → let p = EM→ΩEM+1 0 x in
      cong₂+₁ p (cong₂ (_+ₖ_ {G = A} {n = 1}) p p) ∙ cong (p ∙_) (cong₂+₁ p p) ∙ law 0 x)
    raise (suc n) = step (suc n) (triple (suc (suc n))) refl (λ x → let p = EM→ΩEM+1 (suc n) x in
      cong₂+₂ n p (cong₂ (_+ₖ_ {G = A} {n = suc (suc n)}) p p) ∙ cong (p ∙_) (cong₂+₂ n p p) ∙ law (suc n) x)

  abstract
    lift : (n : ℕ) → isEquiv (triple 0) → isEquiv (triple n)
    lift zero h = h
    lift (suc n) h = raise n (lift n h)

    on-classes : (n : ℕ) (X : Type₀) → isEquiv (triple 0) →
      isEquiv (ST.map (λ (f : X → EM A n) (x : X) → triple n (f x)))
    on-classes n X h = isoToIsEquiv (ST.setTruncIso e)
      where
      eq : EM A n ≃ EM A n
      eq = triple n , lift n h
      e : Iso (X → EM A n) (X → EM A n)
      Iso.fun e f x = triple n (f x)
      Iso.inv e f x = invEq eq (f x)
      Iso.sec e f = funExt λ x → secEq eq (f x)
      Iso.ret e f = funExt λ x → retEq eq (f x)
