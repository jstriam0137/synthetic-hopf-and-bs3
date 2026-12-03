{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.ConnectedEquivalence where

-- A map between connected pointed types is an equivalence when its
-- based loop map is an equivalence.  The extension away from the
-- basepoint is connected elimination into propositions, without paths
-- chosen at arbitrary points.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.WhiteheadsLemma using (congEquiv→Equiv)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
import Cubical.HITs.SetTruncation as ST

module Construction {ℓ : Level} {A B : Type ℓ}
  (a₀ : A) (connA : isConnected 2 A) (connB : isConnected 2 B)
  (f : A → B) (loop-equivalence : isEquiv (cong {x = a₀} {y = a₀} f)) where

  private
    module Base = isConnectedPoint 1
      {B = λ b → isEquiv (cong {x = a₀} {y = b} f)}
      connA (λ _ → isPropIsEquiv _) (a₀ , loop-equivalence)

    module All = isConnectedPoint 1
      {B = λ a → (b : A) → isEquiv (cong {x = a} {y = b} f)}
      connA (λ _ → isPropΠ λ _ → isPropIsEquiv _) (a₀ , Base.elim)

  is-equivalence : isEquiv f
  is-equivalence = congEquiv→Equiv f
    (isEquivFromIsContr (ST.map f)
      (isOfHLevelRetractFromIso 0 setTruncTrunc2Iso connA)
      (isOfHLevelRetractFromIso 0 setTruncTrunc2Iso connB))
    All.elim
