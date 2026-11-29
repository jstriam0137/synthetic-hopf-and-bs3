{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.MatchingCocycles where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ; compPathl-cancel)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.Cellular.TorusCohomology using (loop-at-loop)

private
  variable
    ℓA ℓB ℓE ℓT ℓZ : Level

module Matching {A : Type ℓA} {B : Type ℓB} {E : Type ℓE} {T : Type ℓT}
  (l : E → A) (r : E → B) (a : A → T) (b : B → T)
  (glue : (e : E) → a (l e) ≡ b (r e)) (Z : Pointed ℓZ) where

  projection : P.Pushout l r → T
  projection (P.inl x) = a x
  projection (P.inr y) = b y
  projection (P.push e i) = glue e i

  comparison : (k : P.Pushout l r → typ (Ω Z)) (h : T → typ (Ω Z))
    → ((x : A) → k (P.inl x) ≡ h (a x))
    → ((y : B) → k (P.inr y) ≡ h (b y))
    → ((t : E → typ (Ω (Ω Z)))
       → PT.∥ (Σ[ s ∈ (B → typ (Ω (Ω Z))) ]
          ((e : E) → s (r e) ≡ t e)) ∥₁)
    → PT.∥ k ≡ (λ x → h (projection x)) ∥₁
  comparison k h left right extend = PT.map assemble
    (extend (λ e → fst (loop-at-loop Z (h (b (r e)))) (defect e)))
    where
    edge : (e : E) → k (P.inl (l e)) ≡ k (P.inr (r e))
    edge e = cong k (P.push e)
    target : (e : E) → h (a (l e)) ≡ h (b (r e))
    target e = cong h (glue e)
    gap : (e : E) → k (P.inr (r e)) ≡ h (b (r e))
    gap e = sym (edge e) ∙∙ left (l e) ∙∙ target e
    defect : (e : E) → h (b (r e)) ≡ h (b (r e))
    defect e = sym (right (r e)) ∙ gap e

    assemble : (Σ[ s ∈ (B → typ (Ω (Ω Z))) ]
      ((e : E) → s (r e) ≡ fst (loop-at-loop Z (h (b (r e)))) (defect e)))
      → k ≡ (λ x → h (projection x))
    assemble (s , ok) = funExt homotopy
      where
      endloop : (y : B) → h (b y) ≡ h (b y)
      endloop y = invEq (loop-at-loop Z (h (b y))) (s y)
      edgeok : (e : E) → endloop (r e) ≡ defect e
      edgeok e = cong (invEq (loop-at-loop Z (h (b (r e))))) (ok e)
        ∙ retEq (loop-at-loop Z (h (b (r e)))) (defect e)

      homotopy : (x : P.Pushout l r) → k x ≡ h (projection x)
      homotopy (P.inl x) = left x
      homotopy (P.inr y) = right y ∙ endloop y
      homotopy (P.push e i) = transport
        (sym (PathP≡doubleCompPathˡ (edge e) (left (l e))
          (right (r e) ∙ endloop (r e)) (target e)))
        (sym (compPathl-cancel (right (r e)) (gap e))
          ∙ cong (right (r e) ∙_) (sym (edgeok e))) i

module OnPushout {J : Type ℓE} {U : Type ℓA} {V : Type ℓB}
  (u : J → U) (v : J → V) (Z : Pointed ℓZ) where
  module M = Matching {T = P.Pushout u v} u v P.inl P.inr P.push Z

  projection-id : (x : P.Pushout u v) → M.projection x ≡ x
  projection-id (P.inl x) = refl
  projection-id (P.inr y) = refl
  projection-id (P.push j i) k = P.push j i

  comparison : (k h : P.Pushout u v → typ (Ω Z))
    → ((x : U) → k (P.inl x) ≡ h (P.inl x))
    → ((y : V) → k (P.inr y) ≡ h (P.inr y))
    → ((t : J → typ (Ω (Ω Z)))
       → PT.∥ (Σ[ s ∈ (V → typ (Ω (Ω Z))) ]
          ((j : J) → s (v j) ≡ t j)) ∥₁)
    → PT.∥ k ≡ h ∥₁
  comparison k h left right extend = PT.map
    (λ p → p ∙ funExt (λ x → cong h (projection-id x)))
    (M.comparison k h left right extend)
