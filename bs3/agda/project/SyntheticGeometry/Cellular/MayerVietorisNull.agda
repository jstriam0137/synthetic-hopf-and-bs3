{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.MayerVietorisNull where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (PathP≡compPath)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    ℓO ℓL ℓR ℓZ : Level

-- A relative square obtained from the complete loop-valued residue.
-- No truncation or uniqueness condition is imposed on the target Z.
match-paths : {Z : Type ℓZ} {z b c : Z}
  (u v : z ≡ z) (p : z ≡ b) (s : b ≡ c) (q : z ≡ c)
  → (p ∙ s) ∙ sym q ≡ sym u ∙ v
  → (u ∙ p) ∙ s ≡ v ∙ q
match-paths u v p s q h =
  sym (assoc u p s)
  ∙ cong (u ∙_) (rUnit (p ∙ s)
    ∙ cong ((p ∙ s) ∙_) (sym (lCancel q))
    ∙ assoc (p ∙ s) (sym q) q)
  ∙ cong (λ k → u ∙ (k ∙ q)) h
  ∙ assoc u (sym u ∙ v) q
  ∙ cong (_∙ q) (assoc u (sym u) v
    ∙ cong (_∙ v) (rCancel u) ∙ sym (lUnit v))

module Tests {O : Type ℓO} {L : Type ℓL} {R : Type ℓR}
  (l : O → L) (r : O → R) (a : O) (Z : Type ℓZ) where

  NullRestrictions : Type (ℓ-max ℓO (ℓ-max ℓL (ℓ-max ℓR ℓZ)))
  NullRestrictions = (f : L → Z) (g : R → Z)
    → PT.∥ ((x : O) → f (l x) ≡ g (r x)) ∥₁
    → PT.∥ (((x : L) → f (l a) ≡ f x)
         × ((y : R) → g (r a) ≡ g y)) ∥₁

  LoopRestrictionsSurject : Type (ℓ-max ℓO (ℓ-max ℓL (ℓ-max ℓR ℓZ)))
  LoopRestrictionsSurject = (z : Z) (k : O → z ≡ z)
    → PT.∥ (Σ[ u ∈ (L → z ≡ z) ] Σ[ v ∈ (R → z ≡ z) ]
       ((x : O) → k x ≡ sym (u (l x)) ∙ v (r x))) ∥₁

  -- This is the representative form of Mayer--Vietoris used by the
  -- original orbit proof, retaining the full path-valued matching datum.
  mayer-vietoris-null : NullRestrictions → LoopRestrictionsSurject
    → (f : Pushout l r → Z)
    → PT.∥ ((x : Pushout l r) → f (inl (l a)) ≡ f x) ∥₁
  mayer-vietoris-null restriction difference f =
    PT.rec PT.squash₁ build
      (restriction (λ x → f (inl x)) (λ y → f (inr y))
        PT.∣ cross ∣₁)
    where
    z = f (inl (l a))

    cross : (x : O) → f (inl (l x)) ≡ f (inr (r x))
    cross x = cong f (push x)

    build : (((x : L) → z ≡ f (inl x))
            × ((y : R) → f (inr (r a)) ≡ f (inr y)))
      → PT.∥ ((x : Pushout l r) → z ≡ f x) ∥₁
    build (p , q₀) = PT.map assemble (difference z residue)
      where
      q : (y : R) → z ≡ f (inr y)
      q y = cross a ∙ q₀ y

      residue : O → z ≡ z
      residue x = (p (l x) ∙ cross x) ∙ sym (q (r x))

      assemble : (Σ[ u ∈ (L → z ≡ z) ] Σ[ v ∈ (R → z ≡ z) ]
        ((x : O) → residue x ≡ sym (u (l x)) ∙ v (r x)))
        → (x : Pushout l r) → z ≡ f x
      assemble (u , v , h) (inl x) = u x ∙ p x
      assemble (u , v , h) (inr y) = v y ∙ q y
      assemble (u , v , h) (push x i) =
        transport (sym (PathP≡compPath (u (l x) ∙ p (l x))
          (cross x) (v (r x) ∙ q (r x))))
          (match-paths (u (l x)) (v (r x))
            (p (l x)) (cross x) (q (r x)) (h x)) i
