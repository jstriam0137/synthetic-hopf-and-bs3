{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthSuspensions where

-- The final four suspensions of the tenth stem are onto.
-- No order or presentation of a tenth-stem group is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isSurjective; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compSurjective; isPropIsSurjective; GroupEquiv→GroupHom)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SixClassification using (P)
open import MuClassification using (Candidate; exists; C₂)
import JamesSuspension as James
import HopfCoordinates as H
import NineKernel as K
import NineWhitehead as W
import CriticalEleven as Critical
import NextTargets

A : ℕ → Group₀
A n = π'Gr (9 + n) (S₊∙ n)

private
  suspension : (n : ℕ) → GroupHom (A (suc n)) (A (suc (suc n)))
  suspension n = suspMapπ'Hom {A = S₊∙ (suc n)} (9 + suc n)

E₈ = suspension 7
E₉ = suspension 8
E₁₀ = suspension 9
E₁₁ = suspension 10

module Eight = James.Next 6 15
module Nine = James.Next 7 16
module Ten = James.Next 8 17
module Eleven = Critical.Square

private
  module R₈ = Eight.InRange (5 , refl) (4 , refl)
  module R₉ = Nine.InRange (7 , refl) (6 , refl)
  module R₁₀ = Ten.InRange (9 , refl) (8 , refl)
  module Second = Chart 1 (π'Gr 16 (S₊∙ 15)) (second-stem 11)
  module First = Chart 1 (π'Gr 17 (S₊∙ 17)) (first 14)
  module Integral = James.Integral 18 Critical.Ten.w

  -- The last coordinate in π₁₇(S⁸) dies under suspension.
  -- Its image is nontrivial in every chart, so no choice survives.
  axis : fst H.U
  axis = ((GroupStr.1g (snd C₂) , GroupStr.1g (snd P)) , (1 , tt))

  abstract
    nonzero : (c : Candidate) → ¬ (fst (fst (H.at-eight c)) axis ≡ 1π' 17)
    nonzero c p = fzero≠fone {k = 0} (cong snd
      (sym (retEq e (GroupStr.1g (snd H.U)))
      ∙ cong (invEq e) (IsGroupHom.pres1 (snd (H.at-eight c)) ∙ sym p)
      ∙ retEq e axis))
      where
      open import Cubical.Foundations.Equiv using (_≃_)
      e : fst H.U ≃ fst H.A₈
      e = fst (H.at-eight c)

abstract
  onto-eight : isSurjective E₈
  onto-eight = T.rec (isPropIsSurjective E₈)
    (λ c → R₈.from-kernel Second.bound _ (H.dies c) (nonzero c)) exists

  onto-nine : isSurjective E₉
  onto-nine = R₉.from-kernel First.bound K.wη K.killed W.nonzero

  onto-ten : isSurjective E₁₀
  onto-ten = R₁₀.onto (Integral.injective Critical.Ten.infinite)

  onto-eleven : isSurjective E₁₁
  onto-eleven = Eleven.suspension-onto

-- The first three kernels are exactly the images of the Whitehead
-- square on the third, second and first stable stems respectively.
abstract
  kernel-eight : (x : fst (A 8)) → isInKer E₈ x ≡ isInIm Eight.Current.attaching x
  kernel-eight = Eight.Current.exact (4 , refl) (3 , refl)

  kernel-nine : (x : fst (A 9)) → isInKer E₉ x ≡ isInIm Nine.Current.attaching x
  kernel-nine = Nine.Current.exact (6 , refl) (5 , refl)

  kernel-ten : (x : fst (A 10)) → isInKer E₁₀ x ≡ isInIm Ten.Current.attaching x
  kernel-ten = Ten.Current.exact (8 , refl) (7 , refl)

-- Every stable class lifts to S⁸. Split its lift using the octonionic
-- Hopf projection, giving a presentation by C₂₄ and π₁₇(S⁷).
from-ten = compGroupHom E₁₀ E₁₁
from-nine = compGroupHom E₉ from-ten
from-eight = compGroupHom E₈ from-nine
split = GroupEquiv→GroupHom NextTargets.eighteen-eight
assemble = compGroupHom split from-eight

abstract
  stable-ten : isSurjective from-ten
  stable-ten = compSurjective E₁₀ E₁₁ onto-ten onto-eleven

  stable-nine : isSurjective from-nine
  stable-nine = compSurjective E₉ from-ten onto-nine stable-ten

  stable-eight : isSurjective from-eight
  stable-eight = compSurjective E₈ from-nine onto-eight stable-nine

  onto : isSurjective assemble
  onto = compSurjective split from-eight
    (λ x → T.∣ invEq (fst NextTargets.eighteen-eight) x ,
      secEq (fst NextTargets.eighteen-eight) x ∣₁) stable-eight
