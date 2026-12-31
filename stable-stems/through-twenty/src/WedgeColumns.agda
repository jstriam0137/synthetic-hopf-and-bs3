{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WedgeColumns where

-- For a curried family on a wedge, restriction to either summand is
-- an equivalence on components if the other based family is trivial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Wedge.Base using (_⋁_; proj⋁ₗ; proj⋁ᵣ)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)

module On (V : Type₀) (A B : Pointed₀) (D : AbGroup ℓ-zero) (n : ℕ) where
  Y = EM D n
  X = A ⋁ B
  P = V → X → Y

  first : (V → typ A → Y) → P
  first t v x = t v (proj⋁ₗ {A = A} {B} x)

  second : (V → typ B → Y) → P
  second t v x = t v (proj⋁ᵣ {A = A} {B} x)

  trivial : Pointed₀ → Type₀
  trivial Z = isContr S.∥ (V → Z →∙ EM∙ D n) ∥₂

  private
    module At (Z : Pointed₀) (p : V → Y) where
      Q = (v : V) → Z →∙ (Y , p v)
      constant : Q
      constant v = const∙ _ _

      collapse : trivial Z → (g : Q) → S.∣ constant ∣₂ ≡ S.∣ g ∣₂
      collapse c g = isContr→isProp
        (subst (λ W → isContr S.∥ W ∥₂)
          (λ i → (v : V) → Z →∙ isHomogeneousEM {G = D} n (p v) i) c) _ _

    left : P → V → typ A → Y
    left t v x = t v (inl x)
    right : P → V → typ B → Y
    right t v x = t v (inr x)

    left-sec : trivial B → (t : P) → S.∣ first (left t) ∣₂ ≡ S.∣ t ∣₂
    left-sec c t = cong S.∣_∣₂ (funExt λ v → funExt (start v))
      ∙ cong (S.map rebuild) (W.collapse c g)
      ∙ cong S.∣_∣₂ (funExt λ v → funExt (end v))
      where
      module W = At B (λ v → left t v (pt A))
      g : W.Q
      g v = right t v , cong (t v) (sym (push tt))
      rebuild : W.Q → P
      rebuild b v (inl x) = left t v x
      rebuild b v (inr y) = fst (b v) y
      rebuild b v (push tt i) = snd (b v) (~ i)
      start : (v : V) (x : X) → first (left t) v x ≡ rebuild W.constant v x
      start v (inl x) = refl
      start v (inr y) = refl
      start v (push tt i) = refl
      end : (v : V) (x : X) → rebuild g v x ≡ t v x
      end v (inl x) = refl
      end v (inr y) = refl
      end v (push tt i) = refl

    right-sec : trivial A → (t : P) → S.∣ second (right t) ∣₂ ≡ S.∣ t ∣₂
    right-sec c t = cong S.∣_∣₂ (funExt λ v → funExt (start v))
      ∙ cong (S.map rebuild) (W.collapse c g)
      ∙ cong S.∣_∣₂ (funExt λ v → funExt (end v))
      where
      module W = At A (λ v → right t v (pt B))
      g : W.Q
      g v = left t v , cong (t v) (push tt)
      rebuild : W.Q → P
      rebuild b v (inl x) = fst (b v) x
      rebuild b v (inr y) = right t v y
      rebuild b v (push tt i) = snd (b v) i
      start : (v : V) (x : X) → second (right t) v x ≡ rebuild W.constant v x
      start v (inl x) = refl
      start v (inr y) = refl
      start v (push tt i) = refl
      end : (v : V) (x : X) → rebuild g v x ≡ t v x
      end v (inl x) = refl
      end v (inr y) = refl
      end v (push tt i) = refl

  abstract
    first-only : trivial B → isEquiv (S.map first)
    first-only c = isoToIsEquiv (iso (S.map first) (S.map left)
      (S.elim (λ _ → S.isSetPathImplicit) (left-sec c))
      (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl))

    second-only : trivial A → isEquiv (S.map second)
    second-only c = isoToIsEquiv (iso (S.map second) (S.map right)
      (S.elim (λ _ → S.isSetPathImplicit) (right-sec c))
      (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl))
