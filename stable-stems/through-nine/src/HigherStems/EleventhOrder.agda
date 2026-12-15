{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EleventhOrder where

-- Every member of the specified stem-eleven Toda bracket is killed
-- by eight. The shifted bracket lies in the already vanishing fourth
-- stem. This is an annihilation bound, not an exact-order assertion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; suspended-source-zero)
import HigherStems.HopfPrimary as Hopf
import HigherStems.Eleventh as Eleven
import HigherStems.FourthVanishing as Fourth
import HigherStems.TodaShuffle as Shuffle

module R = Stem 11

private
  last : S₊∙ 23 →∙ S₊∙ 23
  last = degree 22 8
  module Shift = Shuffle.For Eleven.left Eleven.middle Eleven.right last

class-at : Eleven.Candidate → (k : ℕ) → fst (R.G k)
class-at c k = fst (fst (R.stabilize k)) (fst c)

module WithPeriods
  (third-period : pos 24 ℤ[ Hopf.Three.G 0 ]· ST.∣ Hopf.ν 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Three.G 0)))
  (seventh-period : pos 240 ℤ[ Hopf.Seven.G 0 ]· ST.∣ Hopf.σ 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Seven.G 0))) where
  private
    module P = Hopf.WithPeriods third-period seventh-period

    last-zero : ST.∣ Eleven.right ∘∙ last ∣₂
      ≡ ST.∣ const∙ (S₊∙ 23) (S₊∙ 20) ∣₂
    last-zero = suspended-source-zero 21 8 (Hopf.ν₂ 14) (P.eight-ν₂ 14)

    last-null : PT.∥ Shift.Inner.RightNull ∥₁
    last-null = Iso.fun ST.PathIdTrunc₀Iso last-zero

  abstract
    eight-representative : (p : Eleven.Bracket.LeftNull) (q : Eleven.Bracket.RightNull) →
      pos 8 ℤ[ R.G 0 ]· ST.∣ Eleven.representative p q ∣₂
        ≡ GroupStr.1g (snd (R.G 0))
    eight-representative p q = sym (ordinary-source-degree 22 8 (Eleven.representative p q))
      ∙ PT.rec (ST.squash₂ _ _)
        (λ r → Shift.vanishing-classes p q r
          (Fourth.class-zero (Shift.Inner.representative q r))) last-null

    eight-member : (x : Eleven.Bracket.Classes) → Eleven.Bracket.Member x →
      pos 8 ℤ[ R.G 0 ]· x ≡ GroupStr.1g (snd (R.G 0))
    eight-member x = PT.rec (ST.squash₂ _ _)
      (λ { ((p , q) , path) → cong (pos 8 ℤ[ R.G 0 ]·_) (sym path)
        ∙ eight-representative p q })

    eight : (c : Eleven.Candidate) →
      pos 8 ℤ[ R.G 0 ]· fst c ≡ GroupStr.1g (snd (R.G 0))
    eight c = eight-member (fst c) (snd c)

    eight-at : (c : Eleven.Candidate) (k : ℕ) →
      pos 8 ℤ[ R.G k ]· class-at c k ≡ GroupStr.1g (snd (R.G k))
    eight-at c k = sym (homPresℤ· (GroupEquiv→GroupHom (R.stabilize k)) (fst c) (pos 8))
      ∙ cong (fst (fst (R.stabilize k))) (eight c)
      ∙ IsGroupHom.pres1 (snd (R.stabilize k))
