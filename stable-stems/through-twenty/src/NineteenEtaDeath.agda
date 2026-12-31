{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenEtaDeath where

-- A triple suspension in the critical kernel kills η on the right.
-- Interchange turns the composite into postcomposition of its
-- suspension with η₁₉. No choice of a particular lift of W₁₉ enters.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms
open import StableStems.ClassicalLow using (first; first-at-one)
open import LowProducts using (η)
open import MuProduct using (module Right)
open import WhiteheadReadout using (module TwoCases)
open import SuspensionComposition using (module Along; raise)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_) renaming (zero to z)
import IndexedSuspensions as I
open import JoinInterchange using (normalize-many)
open import EighteenUpperColumns using (module Nineteen; E₁₉; w; A₁₆; rise; onto)
import GradedInterchange as Sign
import NineKernel
open IsGroupHom

module Column = NineKernel.James.Degree 17 36 using (E; attaching; preimage)
open Column public using (attaching; E)
pre = Right.by-η (S₊∙ 19) 34
post = π'∘∙Hom 37 (raise 2 1 17 HopfMap)

private
  abstract
    same : (k : ℕ) → I.Maps.pack (suc (k + 2)) (suc (k + 1)) (raise 2 1 (suc k) HopfMap)
      ≡ I.Maps.pack (suc (k + 2)) (suc (k + 1)) (η k)
    same z = refl
    same (suc k) = cong I.Maps.step (same k)

    compare : η 34 ≡ raise 2 1 35 HopfMap
    compare = sym (I.Maps.unpack 37 36 _ _ (same 34))

  module Order = TwoCases (first 34) using (cases)
  module Swap (g : S₊∙ 34 →∙ S₊∙ 16) = Sign.Square.Raised 2 1 33 15 HopfMap g refl refl refl refl
    (fst (Along.ordinary 2 1 34 HopfMap)) (fst (Along.ordinary 2 1 16 HopfMap)) refl refl
    (normalize-many 2 1 35 HopfMap) (normalize-many 2 1 17 HopfMap)

abstract
  interchange : (x : fst A₁₆) → fst pre (fst rise x) ≡ fst post (fst E₁₉ (fst rise x))
  interchange = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong (λ z → ST.∣ raise 33 15 3 g ∘∙ z ∣₂) compare ∙ Swap.positive g 125 refl

  vanishes : (u : π' 37 (S₊∙ 19)) → isInKer E₁₉ u → isInKer pre u
  vanishes u t = T.rec (ST.squash₂ _ _) (λ { (x , p) → cong (fst pre) (sym p) ∙ interchange x
    ∙ cong (fst post) (cong (fst E₁₉) p ∙ t) ∙ pres1 (snd post) }) (onto u)

  zero : (x : π' 38 (S₊∙ 37)) → isInKer attaching x
  zero x = Sum.rec (λ z → cong (fst attaching) z ∙ pres1 (snd attaching))
    (λ p → cong (fst attaching) (p ∙ first-at-one 34)
      ∙ vanishes w Nineteen.square-suspends-to-zero) (Order.cases x)

  injective : isInjective E
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Column.preimage (17 , refl) (16 , refl) x p)
