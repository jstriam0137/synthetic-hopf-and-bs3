{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableEta where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.FourthStem using (q; chart; eta-onto)
open import StemSeven.ThirdPrimary using (covers)
open import StemSeven.JamesCorrection using (precompose)
open import StemSeven.FifthStem using (eight)
open import StemSeven.TwoRims using (four)
open import StemSeven.LowerRims using (module B)
import StemSeven.EightRun as Via
import StemSeven.RimRunQuaternion as R
import StemSeven.TripleBoundary as Triple
import TwoClassGroup

private
  module H = R.On q chart
  module V = H.V
  module U = H.U
  module P = Via.AtTarget (S₊∙ 3)
  open IsGroupHom

boundary = Triple.On.boundary q chart covers eta-onto

-- The two consecutive η-products in the James correction.
a₇ : π' 7 (S₊∙ 3)
a₇ = precompose H.a
a₈ : π' 8 (S₊∙ 3)
a₈ = R.pre a₇

abstract
  -- The fourth rim test detects the second product after suspension.
  survives-eight : ¬ a₈ ≡ 1π' 8
  survives-eight p = four (H.column ∙ cong (fst U.E) p ∙ pres1 (snd U.E))

  survives-seven : ¬ a₇ ≡ 1π' 7
  survives-seven p = survives-eight (cong R.pre p ∙ pres1 (snd P.h))

  -- In degree seven, the quaternionic boundary on the suspended
  -- coordinate is injective and has just two possible values.
  cases-seven : (x : π' 7 (S₊∙ 3)) → T.∥ (x ≡ 1π' 7) ⊎ (x ≡ a₇) ∥₁
  cases-seven x = T.map (λ
    { (inl p) → inl (V.injective x p)
    ; (inr p) → inr (isInjective→isMono (compGroupHom V.E V.∂)
        V.injective {x = x} {y = a₇} (p ∙ cong (fst V.∂) H.M.correction)) })
    (boundary (fst V.E x))

  -- The seven-sphere factorization in degree eight forces a common
  -- right factor η₇. Hence precomposition carries the two cases over.
  eta-onto-eight : isSurjective P.h
  eta-onto-eight x = T.rec T.squash₁ (λ { (a , b , p) →
    subst P.Hit p (P.after a ST.∣ b ∣₂ (Via.seven ST.∣ b ∣₂)) }) (eight x)

  cases-eight : (x : π' 8 (S₊∙ 3)) → T.∥ (x ≡ 1π' 8) ⊎ (x ≡ a₈) ∥₁
  cases-eight x = T.rec T.squash₁ (λ { (y , p) → T.map
    (λ { (inl r) → inl (sym p ∙ cong R.pre r ∙ pres1 (snd P.h))
       ; (inr r) → inr (sym p ∙ cong R.pre r) }) (cases-seven y) }) (eta-onto-eight x)

private
  module Seven = TwoClassGroup.At (π'Gr 6 (S₊∙ 3)) a₇ survives-seven cases-seven
  module Eight = TwoClassGroup.At (π'Gr 7 (S₊∙ 3)) a₈ survives-eight cases-eight

seven-three : GroupEquiv (ℤGroup/ 2) (π'Gr 6 (S₊∙ 3))
seven-three = Seven.equivalence

seven-three-at-one : fst (fst seven-three) (1 , tt) ≡ a₇
seven-three-at-one = Seven.at-one

eight-three : GroupEquiv (ℤGroup/ 2) (π'Gr 7 (S₊∙ 3))
eight-three = Eight.equivalence

eight-three-at-one : fst (fst eight-three) (1 , tt) ≡ a₈
eight-three-at-one = Eight.at-one
