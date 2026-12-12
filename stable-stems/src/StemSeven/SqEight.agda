{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SqEight where

-- The only fibre assumption is propositionally truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; _→∙_)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Nat.Properties using (injSuc; snotz)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
open import StemSeven.FibreTotal using (module Fibres)
import StemSeven.TopWitness as Top

private
  different : ¬ (7 ≡ 14)
  different p = snotz (injSuc (injSuc (injSuc (injSuc (injSuc (injSuc (injSuc (sym p))))))))

module On (h : S₊∙ 15 →∙ S₊∙ 8) (chart : PT.∥ fiber (fst h) north ≃ S₊ 7 ∥₁) where
  C = cofib∙ (fst h)
  module S = Iter.SphereMap 14 7 (fst h)

  private
    open Fibres h
    abstract
      classes : PT.∥ Thom.Classes 8 (typ C) ∥₁
      classes = PT.map (λ q → Thom.SphereFamily.classes 6 14 different north D q total) chart

  abstract
    witness : SqW.Witness C 8 8 ≤-refl
    witness = Top.On.witness C 7 classes

  module Stage = S.Square 8 8 ≤-refl witness using (bound; persists)
  open Stage public using (bound)

  abstract
    suspended : (r : ℕ) → SqW.Witness (cofib∙ (S.iter r)) (r + 8) 8 (bound r)
    suspended = Stage.persists
