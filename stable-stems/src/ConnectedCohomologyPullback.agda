{-# OPTIONS --safe --cubical --guardedness #-}
module ConnectedCohomologyPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFun; module elim)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.Algebra.Group.Morphisms

restriction : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (n : ℕ) (f : A → B)
  → isConnectedFun (suc (suc (suc n))) f
  → GroupEquiv (coHomGr (suc n) B) (coHomGr (suc n) A)
restriction n f con .fst = isoToEquiv (ST.setTruncIso
  (elim.isIsoPrecompose f (suc (suc (suc n)))
    (λ _ → coHomK (suc n) , T.isOfHLevelTrunc (suc (suc (suc n)))) con))
restriction n f con .snd = coHomMorph (suc n) f .snd
