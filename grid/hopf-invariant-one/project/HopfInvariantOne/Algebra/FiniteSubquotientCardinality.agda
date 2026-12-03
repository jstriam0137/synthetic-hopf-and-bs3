{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.FiniteSubquotientCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
import Cubical.Foundations.Isomorphism
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.DecidablePredicate
open import Cubical.Data.FinSet.Cardinality
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.Nat using (_·_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (Im; Ker; isInIm)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.FiniteExactImage as FI
import HopfInvariantOne.Algebra.FiniteKernelExtension as Ext

module At {X C : AbGroup ℓ-zero} (q : AbGroupHom X C) (x : isFinSet (X .fst)) (c : isFinSet (C .fst)) where
  image : isFinSet (Im q)
  image = isFinSetSub (_ , c) (λ a → _ , FI.image-decidable {A = X} {B = C} q x c a)
  kernel : isFinSet (Ker q)
  kernel = isFinSetFiber (_ , x) (_ , c) (q .fst) _

  -- No section of the quotient is chosen. All occupied fibers are
  -- torsors for the kernel, so the cardinal of each fiber agrees.
  size : card (_ , x) ≡ card (_ , kernel) · card (_ , image)
  size = sumCardFiber (_ , x) (_ , image) cover
    ∙ sumConst (_ , image) _ (card (_ , kernel)) λ a →
      cardEquiv (_ , isFinSetFiber (_ , x) (_ , image) cover a) (_ , kernel)
        (PT.map (λ w → invEquiv (Cubical.Foundations.Isomorphism.isoToEquiv (Ext.At.shift {X = X} {C = C} q a w))) (a .snd))
    where cover = Ext.At.cover {X = X} {C = C} q

  covered : {H : AbGroup ℓ-zero} (f : AbGroupHom H C) (h : isFinSet (H .fst))
    → ((a : C .fst) → isInIm q a → isInIm f a) → card (_ , image) ≤ card (_ , h)
  covered {H} f h cover = ≤-trans
    (card↪Inequality' (_ , image) (_ , imf) into (injEmbedding is-set λ e → Σ≡Prop (λ _ → PT.squash₁) (cong fst e)))
    (card↠Inequality' (_ , h) (_ , imf) (Ext.At.cover {X = H} {C = C} f)
      λ a → PT.map (λ w → w .fst , Σ≡Prop (λ _ → PT.squash₁) (w .snd)) (a .snd))
    where
    imf = isFinSetSub (_ , c) (λ a → _ , FI.image-decidable {A = H} {B = C} f h c a)
    into : Im q → Im f
    into (a , z) = a , cover a z
    is-set : isSet (Im f)
    is-set = isSetΣ (AbGroupStr.is-set (C .snd)) (λ _ → isProp→isSet PT.squash₁)
