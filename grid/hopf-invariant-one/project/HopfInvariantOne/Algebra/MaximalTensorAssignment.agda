{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MaximalTensorAssignment where

-- A nonzero term of an iterated primitive coproduct must hit every
-- tensor slot. At maximal squarefree length every such term is a bijection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSet→Dec∥∥)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.FiniteChoice using (choice)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Algebra.FiniteEmbeddingSaturation using (saturate)

module At (X Y : FinSet ℓ-zero) (small : card X ≤ card Y) (f : X .fst → Y .fst) where
  private
    from-section : ((y : Y .fst) → fiber f y) → isEquiv f
    from-section s = isoToIsEquiv (iso f g section-law retract-law)
      where
      g : Y .fst → X .fst
      g y = s y .fst
      section-law : ∀ y → f (g y) ≡ y
      section-law y = s y .snd
      mono : ∀ a b → g a ≡ g b → a ≡ b
      mono a b p = sym (section-law a) ∙ cong f p ∙ section-law b
      onto : isSurjection g
      onto = saturate Y X g mono small
      retract-law : ∀ x → g (f x) ≡ x
      retract-law x = PT.rec (isFinSet→isSet (X .snd) _ _)
        (λ { (y , p) → cong (λ v → g (f v)) (sym p) ∙ cong g (section-law y) ∙ p }) (onto x)

  bijective : (b : Y .fst → Bool)
    → (∀ y → ((x : X .fst) → f x ≡ y → Empty.⊥) → b y ≡ false)
    → (∀ y → b y ≡ true) → isEquiv f
  bijective b vacant live = PT.rec (isPropIsEquiv f) from-section (choice Y (fiber f) hit)
    where
    hit : isSurjection f
    hit y with isFinSet→Dec∥∥ (isFinSetFiber X Y f y)
    ... | yes z = z
    ... | no missing = Empty.rec (false≢true (sym (vacant y (λ x p → missing PT.∣ x , p ∣₁)) ∙ live y))

  only : (e : isEquiv f) (x : X .fst) → (z : X .fst) → f z ≡ f x → z ≡ x
  only e x z p = sym (retEq (f , e) z) ∙ cong (invEq (f , e)) p ∙ retEq (f , e) x
