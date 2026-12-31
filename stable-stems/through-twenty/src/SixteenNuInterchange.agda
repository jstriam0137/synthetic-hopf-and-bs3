{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenNuInterchange where

-- The parity is positive in bidegree (3,16). Reflect vanishing
-- without choosing representatives of the stable sixteenth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'Gr; -π'; -Π)
open import SuspensionComposition using (S; iterate; raise; module Along)
open import ReadSuspensions using (on-map)
open import JoinInterchange using (normalize-many)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StablePrecomposition using (module StableRight)
import StableIterate
import GradedInterchange as Sign
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

module At (a : S 6 →∙ S 3) where
  pre = Pre.With.At.by (raise 6 3 57 a) (S 45)
  post = π'∘∙Hom 64 (raise 6 3 42 a)
  E = iterate 56 40 5
  F = iterate 56 40 8
  module Swap (g : S 56 →∙ S 40) = Sign.Square.Raised 6 3 56 40 a g refl refl refl refl
    (fst (Along.ordinary 6 3 57 a)) (fst (Along.ordinary 6 3 41 a)) refl refl
    (normalize-many 6 3 58 a) (normalize-many 6 3 42 a)

  abstract
    sign : (y : π' 57 (S 40)) → fst pre (fst E y) ≡ fst post (fst F y)
    sign = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst pre) (on-map 56 40 5 g) ∙ Swap.positive g 539 refl
        ∙ cong (fst post) (sym (on-map 56 40 8 g))

  module Given (zero : (x : π' 62 (S 45)) → isInKer pre x) where
    abstract
      left : (y : π' 65 (S 48)) → isInKer post y
      left y = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (fst post) (sym t) ∙ sym (sign v) ∙ zero (fst E v) })
        (StableIterate.At.onto 56 40 23 refl 8 y)

      negative : (f : S 64 →∙ S 48) → isInKer (π'∘∙Hom 64 (-Π (raise 6 3 42 a))) ∣ f ∣₂
      negative f = let g = StableRight.precompose 16 31 f (S 45) in
        IsGroupHom.presinv (snd g) ∣ raise 6 3 42 a ∣₂
          ∙ cong (-π' 64) (left ∣ f ∣₂) ∙ GroupTheory.inv1g (π'Gr 64 (S 45))
