{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EtaPrimary where

-- The same suspended Hopf map marked by StableStems.ClassicalLow.first.
-- Its order bound is already closed by the existing two-class calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SuspendedEtaChain using (η₃; four-three-choice)
import TwoClassGroup

module One = Stem 1

η : (k : ℕ) → One.Representative k
η = One.suspend η₃

private
  module Base = TwoClassGroup.Covered (One.G 0) ST.∣ η₃ ∣₂ four-three-choice

abstract
  two-η : (k : ℕ) → pos 2 ℤ[ One.G k ]· ST.∣ η k ∣₂
    ≡ GroupStr.1g (snd (One.G k))
  two-η k =
    cong (pos 2 ℤ[ One.G k ]·_) (sym (One.on-representative η₃ k))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom (One.stabilize k)) ST.∣ η₃ ∣₂ (pos 2))
    ∙ cong (fst (fst (One.stabilize k))) (Base.exponent-two ST.∣ η₃ ∣₂)
    ∙ IsGroupHom.pres1 (snd (One.stabilize k))
