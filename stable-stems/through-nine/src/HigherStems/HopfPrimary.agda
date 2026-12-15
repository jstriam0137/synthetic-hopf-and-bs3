{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.HopfPrimary where

-- Integral representatives of the 2-primary components of the actual
-- marked Hopf classes.  No localization functor or K-theory is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (pinchMultiple; pinchMultiple-class)
open import StemThree.TwoPrimaryReadout using (multiply)
import CayleyDicksonPointedProjection as Quaternion
import BS3OctonionicProjection as Octonion

module Three = Stem 3
module Seven = Stem 7

ν : (k : ℕ) → Three.Representative k
ν = Three.suspend (suspMap 6 Quaternion.projection-pointed)

σ : (k : ℕ) → Seven.Representative k
σ = Seven.suspend (suspMap 14 Octonion.projection)

abstract
  -- 9 ≡ 1 mod 8 and 9 ≡ 0 mod 3.
  ν₂ : (k : ℕ) → Three.Representative k
  ν₂ k = pinchMultiple 9 (ν k)

  ν₂-class : (k : ℕ) → ST.∣ ν₂ k ∣₂ ≡ pos 9 ℤ[ Three.G k ]· ST.∣ ν k ∣₂
  ν₂-class k = sym (pinchMultiple-class (Three.index k) 9 (ν k))

  -- 225 ≡ 1 mod 16 and 225 ≡ 0 mod 15.
  σ₂ : (k : ℕ) → Seven.Representative k
  σ₂ k = pinchMultiple 225 (σ k)

  σ₂-class : (k : ℕ) → ST.∣ σ₂ k ∣₂ ≡ pos 225 ℤ[ Seven.G k ]· ST.∣ σ k ∣₂
  σ₂-class k = sym (pinchMultiple-class (Seven.index k) 225 (σ k))

private
  abstract
    transport-period : (s n : ℕ) (f : Stem.Representative s 0) →
      pos n ℤ[ Stem.G s 0 ]· ST.∣ f ∣₂ ≡ GroupStr.1g (snd (Stem.G s 0)) →
      (k : ℕ) → pos n ℤ[ Stem.G s k ]· ST.∣ Stem.suspend s f k ∣₂
        ≡ GroupStr.1g (snd (Stem.G s k))
    transport-period s n f period k =
      cong (pos n ℤ[ Stem.G s k ]·_) (sym (Stem.on-representative s f k))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (Stem.stabilize s k)) ST.∣ f ∣₂ (pos n))
      ∙ cong (fst (fst (Stem.stabilize s k))) period
      ∙ IsGroupHom.pres1 (snd (Stem.stabilize s k))

-- The client discharges both hypotheses from the existing 0--7 proofs.
module WithPeriods
  (third-period : pos 24 ℤ[ Three.G 0 ]· ST.∣ ν 0 ∣₂ ≡ GroupStr.1g (snd (Three.G 0)))
  (seventh-period : pos 240 ℤ[ Seven.G 0 ]· ST.∣ σ 0 ∣₂ ≡ GroupStr.1g (snd (Seven.G 0))) where

  abstract
    ν-period : (k : ℕ) → pos 24 ℤ[ Three.G k ]· ST.∣ ν k ∣₂ ≡ GroupStr.1g (snd (Three.G k))
    ν-period = transport-period 3 24 (ν 0) third-period

    σ-period : (k : ℕ) → pos 240 ℤ[ Seven.G k ]· ST.∣ σ k ∣₂ ≡ GroupStr.1g (snd (Seven.G k))
    σ-period = transport-period 7 240 (σ 0) seventh-period

    eight-ν₂ : (k : ℕ) → pos 8 ℤ[ Three.G k ]· ST.∣ ν₂ k ∣₂ ≡ GroupStr.1g (snd (Three.G k))
    eight-ν₂ k = cong (pos 8 ℤ[ Three.G k ]·_) (ν₂-class k)
      ∙ sym (multiply (Three.G k) ST.∣ ν k ∣₂ 8 9)
      ∙ multiply (Three.G k) ST.∣ ν k ∣₂ 3 24
      ∙ cong (pos 3 ℤ[ Three.G k ]·_) (ν-period k) ∙ rUnitℤ· (Three.G k) (pos 3)

    sixteen-ν₂ : (k : ℕ) → pos 16 ℤ[ Three.G k ]· ST.∣ ν₂ k ∣₂ ≡ GroupStr.1g (snd (Three.G k))
    sixteen-ν₂ k = multiply (Three.G k) ST.∣ ν₂ k ∣₂ 2 8
      ∙ cong (pos 2 ℤ[ Three.G k ]·_) (eight-ν₂ k) ∙ rUnitℤ· (Three.G k) (pos 2)

    sixteen-σ₂ : (k : ℕ) → pos 16 ℤ[ Seven.G k ]· ST.∣ σ₂ k ∣₂ ≡ GroupStr.1g (snd (Seven.G k))
    sixteen-σ₂ k = cong (pos 16 ℤ[ Seven.G k ]·_) (σ₂-class k)
      ∙ sym (multiply (Seven.G k) ST.∣ σ k ∣₂ 16 225)
      ∙ multiply (Seven.G k) ST.∣ σ k ∣₂ 15 240
      ∙ cong (pos 15 ℤ[ Seven.G k ]·_) (σ-period k) ∙ rUnitℤ· (Seven.G k) (pos 15)
