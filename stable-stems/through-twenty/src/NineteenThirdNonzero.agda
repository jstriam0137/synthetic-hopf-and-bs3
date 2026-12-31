{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdNonzero where

-- The lift of ρ and the transition calculation detect the class z on S³.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Sum.Base as Sum
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import ThirdEtaAction using (post; module At)
open import NineteenThirdTransition using (z; Cases)
open import NineteenMuLift using (RhoLift)
import NineteenThirdDetection as Test
open IsGroupHom

abstract
  live : RhoLift → Cases → ¬ (z ≡ 1π' 22)
  live rho cover w = Test.detects rho (λ x → sym (At.square 19 x)
    ∙ T.rec (ST.squash₂ _ _) (Sum.rec (λ p → p) (_∙ w)) (cover (fst (post 19) x)))
