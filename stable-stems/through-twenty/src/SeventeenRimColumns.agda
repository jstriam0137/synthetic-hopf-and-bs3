{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenRimColumns where

-- The two James kernels nearest the stable range.  Their generators
-- are obtained by multiplying the previous Whitehead columns by η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableSecond using (second-stem)
open import LowProducts using (η)
open import WhiteheadReadout using (module TwoCases)
open import MuProduct using (module Right)
open import SuspensionComposition using (iterate)
open import SixteenRimLift using (g; align)
import SixteenEtaNotDouble
import SeventeenSection as S
import SeventeenEtaColumns as Marks
import JamesInvariant
import JamesSuspension
open ST using (∣_∣₂)
open IsGroupHom

module Fourteen = JamesInvariant.James 12 28 (9 , refl) (8 , refl)
module Fifteen = JamesInvariant.James 13 29 (11 , refl) (10 , refl)
module Sixteen = JamesSuspension.Next 14 30
module Seventeen = JamesSuspension.Next 15 31
A₁₅ = Fourteen.Y
A₁₆ = Fifteen.Y
A₁₇ = π'Gr 33 (S₊∙ 17)
E₁₅ = Fifteen.E
E₁₆ = Sixteen.E
E₁₇ = Seventeen.E
H₁₅ = Fourteen.H
H₁₆ = Fifteen.H
double = iterate 33 16 2
wη = fst (Right.by-η (S₊∙ 17) 30) S.w
wη² = fst (Right.by-η (S₊∙ 16) 29) g

private
  module A = TwoCases (first 28) using (cases; one)
  module B = TwoCases (second-stem 27) using (cases; one)
  module C = TwoCases (first 30) using (cases; one)

  abstract
    mark : fst Sixteen.attaching A.one ≡ g
    mark = cong (fst Sixteen.attaching) (first-at-one 28 ∙ cong ∣_∣₂ align)

    second : fst Sixteen.Current.attaching B.one ≡ wη²
    second = cong (fst Sixteen.Current.attaching) Marks.square27
      ∙ cong ∣_∣₂ (sym (∘∙-assoc Sixteen.J.W.w (η 28) (η 29)))
      ∙ cong (fst (Right.by-η (S₊∙ 16) 29)) mark-η
      where
      mark-η : ∣ Sixteen.J.W.w ∘∙ η 28 ∣₂ ≡ g
      mark-η = cong ∣_∣₂ (cong (Sixteen.J.W.w ∘∙_) align)

    first-column : fst Seventeen.Current.attaching C.one ≡ wη
    first-column = cong (fst Seventeen.Current.attaching) (first-at-one 30)

abstract
  live : ¬ (g ≡ 1π' 32)
  live p = SixteenEtaNotDouble.obstruction (const∙ _ _)
    (cong (fst S.E₁₅) (pres1 (snd Fourteen.Previous.Previous.E))
      ∙ pres1 (snd S.E₁₅) ∙ sym p)

  onto : isSurjective E₁₆
  onto = Sixteen.InRange.onto (14 , refl) (13 , refl) λ x p →
    Sum.rec (λ z → z) (λ q → Empty.rec
      (live (sym mark ∙ cong (fst Sixteen.attaching) (sym q) ∙ p))) (A.cases x)

  killed₁₆ : isInKer E₁₆ wη²
  killed₁₆ = cong (fst E₁₆) (sym second) ∙ Sixteen.Current.killed B.one

  sixteen : (x : fst A₁₆) → isInKer E₁₆ x → T.∥ (x ≡ 1π' 33) ⊎ (x ≡ wη²) ∥₁
  sixteen x p = T.map (λ { (v , t) → Sum.map
    (λ q → sym t ∙ cong (fst Sixteen.Current.attaching) q ∙ pres1 (snd Sixteen.Current.attaching))
    (λ q → sym t ∙ cong (fst Sixteen.Current.attaching) q ∙ second)
    (B.cases v) }) (Sixteen.Current.preimage (13 , refl) (12 , refl) x p)

  killed₁₇ : isInKer E₁₇ wη
  killed₁₇ = cong (fst E₁₇) (sym first-column) ∙ Seventeen.Current.killed C.one

  seventeen : (x : fst A₁₇) → isInKer E₁₇ x → T.∥ (x ≡ 1π' 34) ⊎ (x ≡ wη) ∥₁
  seventeen x p = T.map (λ { (v , t) → Sum.map
    (λ q → sym t ∙ cong (fst Seventeen.Current.attaching) q ∙ pres1 (snd Seventeen.Current.attaching))
    (λ q → sym t ∙ cong (fst Seventeen.Current.attaching) q ∙ first-column)
    (C.cases v) }) (Seventeen.Current.preimage (15 , refl) (14 , refl) x p)
