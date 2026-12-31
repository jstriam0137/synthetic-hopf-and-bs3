{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenEtaInterchange where

-- A left η on π₂₈(S¹²) can be tested after raising to S⁴⁶,
-- where it is a right η. The sign is positive in stem sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import SuspensionComposition using (S; iterate; raise; module Post; module Along)
open import ReadSuspensions using (on-map)
open import JoinInterchange using (normalize-many)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
import GradedInterchange as Sign
import StemSeven.EtaPre as Pre

module At (a : S 3 →∙ S 2) where
  pre = Pre.With.At.by (raise 3 2 58 a) (S 45)
  post = π'∘∙Hom 27 (raise 3 2 8 a)
  up = iterate 27 11 34
  rise = iterate 27 10 35
  private
    after = π'∘∙Hom 62 (raise 3 2 43 a)
    E = iterate 57 41 4
    F = iterate 57 41 5
    module Swap (g : S 57 →∙ S 41) = Sign.Square.Raised 3 2 57 41 a g refl refl refl refl
      (fst (Along.ordinary 3 2 58 a)) (fst (Along.ordinary 3 2 42 a)) refl refl
      (normalize-many 3 2 59 a) (normalize-many 3 2 43 a)

    abstract
      sign : (y : π' 58 (S 41)) → fst pre (fst E y) ≡ fst after (fst F y)
      sign = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong (fst pre) (on-map 57 41 4 g) ∙ Swap.positive g 350 refl
          ∙ cong (fst after) (sym (on-map 57 41 5 g))

  abstract
    swap : (x : π' 28 (S 11)) → fst pre (fst up x) ≡ fst rise (fst post x)
    swap x = cong (fst pre) (I.Classes.unpack 61 45 _ _ (split 27 11 30 4 x))
      ∙ sign (fst (iterate 27 11 30) x)
      ∙ cong (fst after) (sym (I.Classes.unpack 62 46 _ _ (split 27 11 30 5 x)))
      ∙ cong (λ h → fst (π'∘∙Hom 62 h) (fst (iterate 27 11 35) x))
          (I.Maps.unpack 46 45 _ _ (I.combine 3 2 8 35 a))
      ∙ sym (Post.natural 27 11 10 (raise 3 2 8 a) 35 x)
