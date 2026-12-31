{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdEtaSquareSwap where

-- Compare the two composites in π₆₅(S⁴⁶). The interchange
-- sign is positive since the left class has even stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import SuspensionComposition using (S; raise; iterate; module Along; module Post)
open import JoinInterchange using (normalize-many)
open import ReadSuspensions using (on-map)
import GradedInterchange as Sign
import IndexedSuspensions as I
open ST using (∣_∣₂)

rise = iterate 21 4 41
up = iterate 21 2 43

module Square (a : S 4 →∙ S 2) where
  private
    module At (x : S 21 →∙ S 4) where
      y = raise 21 4 37 x
      module Swap = Sign.Square.Raised 4 2 58 41 a y refl refl refl refl
        (fst (Along.ordinary 4 2 59 a)) (fst (Along.ordinary 4 2 42 a)) refl refl
        (normalize-many 4 2 60 a) (normalize-many 4 2 43 a)
      abstract
        turns : ∣ raise 21 4 41 x ∘∙ raise 4 2 60 a ∣₂ ≡
          fst up ∣ a ∘∙ x ∣₂
        turns = cong ∣_∣₂ (cong (_∘∙ raise 4 2 60 a)
          (I.Maps.unpack 62 45 _ _ (I.combine 21 4 37 4 x)))
          ∙ Swap.positive 404 refl
          ∙ cong (fst (π'∘∙Hom 64 (raise 4 2 43 a)))
            (cong ∣_∣₂ (I.Maps.unpack 64 47 _ _ (sym (I.combine 21 4 37 6 x)))
              ∙ sym (on-map 21 4 43 x))
          ∙ sym (Post.natural 21 4 2 a 43 ∣ x ∣₂)

  abstract
    turns : (x : S 21 →∙ S 4) → ∣ raise 21 4 41 x ∘∙ raise 4 2 60 a ∣₂ ≡ fst up ∣ a ∘∙ x ∣₂
    turns = At.turns

module Double (h : S 3 →∙ S 2) where
  k = raise 3 2 59 h
  l = raise 3 2 60 h
  right = λ (u : π' 63 (S 45)) → ST.map (_∘∙ (raise 63 62 1 l)) (ST.map (_∘∙ l) u)
  square = h ∘∙ raise 3 2 1 h
  post = π'∘∙Hom 21 square
  private
    abstract
      composite : ∣ l ∘∙ raise 63 62 1 l ∣₂ ≡ ∣ raise 4 2 60 square ∣₂
      composite = cong (fst (π'∘∙Hom 64 l))
        (cong ∣_∣₂ (I.Maps.unpack 64 63 _ _ (I.combine 3 2 1 60 h))
          ∙ sym (on-map 4 3 60 (raise 3 2 1 h)))
        ∙ sym (Post.natural 4 3 2 h 60 ∣ raise 3 2 1 h ∣₂)
        ∙ on-map 4 2 60 square
      compare : (x : S 21 →∙ S 4) →
        right ∣ raise 21 4 41 x ∣₂ ≡ fst up (fst post ∣ x ∣₂)
      compare x = cong ∣_∣₂ (∘∙-assoc (raise 21 4 41 x) l (raise 63 62 1 l))
        ∙ cong (fst (π'∘∙Hom 64 (raise 21 4 41 x))) composite
        ∙ Square.turns square x
  abstract
    exchange : (x : π' 22 (S 4)) → right (fst rise x) ≡ fst up (fst post x)
    exchange = ST.elim (λ _ → ST.isSetPathImplicit) λ x →
      cong right (on-map 21 4 41 x) ∙ compare x
