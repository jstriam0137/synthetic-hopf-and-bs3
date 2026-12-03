{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.FiniteExactImage where

-- Compute the image of q from its finite presentation p, even when the
-- target of q does not yet have decidable equality. This is the
-- constructively important step in finiteness induction on a filtration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.DecidablePredicate
open import Cubical.Data.FinSet.Quotients using (isFinSetQuot)
open import Cubical.Relation.Nullary.DecidablePropositions using (isDecProp)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.IsomorphismTheorems using (isoThm1)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.QuotientImage as Q

image-decidable : {A B : AbGroup ℓ-zero} (p : AbGroupHom A B)
  → isFinSet (A .fst) → isFinSet (B .fst) → (b : B .fst) → isDecProp (isInIm p b)
image-decidable p a b y = isDecProp∃ (_ , a) (λ x → _ , isDecProp≡ (_ , b) (p .fst x) y)

module Exact {A B X : AbGroup ℓ-zero} (p : AbGroupHom A B) (q : AbGroupHom B X)
  (a : isFinSet (A .fst)) (b : isFinSet (B .fst))
  (to : (v : B .fst) → isInKer q v → isInIm p v)
  (from : (v : B .fst) → isInIm p v → isInKer q v) where
  private
    module I = Q.ImageQuotient A B p
    module G = AbGroupStr (B .snd)
    rel : (v w : B .fst) → isDecProp (I.Relation v w)
    rel v w = image-decidable {A = A} {B = B} p a b (v G.- w)
    presentation = isFinSetQuot (_ , b) I.Relation I.relation-equivalence rel
    same : (v : B .fst) → isInIm p v ≡ isInKer q v
    same v = ua (propBiimpl→Equiv PT.squash₁ (AbGroupStr.is-set (X .snd) _ _) (from v) (to v))
    kernel-quotient = subst isFinSet
      (λ i → B .fst SQ./ (λ v w → same (v G.- w) i)) presentation

  finite-image : isFinSet (Im q)
  finite-image = EquivPresIsFinSet (invEquiv (isoToEquiv (isoThm1 q .fst))) kernel-quotient
