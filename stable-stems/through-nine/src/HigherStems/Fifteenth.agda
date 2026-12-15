{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.Fifteenth where

-- A defined integral bracket <120, 2 sigma, sigma>, represented by
-- S^32 -> S^17. Its null composites are 240 sigma and 2 sigma^2.
-- Comparison with the classical 2-local rho bracket is future work.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; pinchMultiple; pinchMultiple-class; target-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.EtaPre as Pre
import HigherStems.HopfPrimary as Hopf
import HigherStems.SigmaSquare as Square
import HigherStems.Toda as Toda

left : S₊∙ 17 →∙ S₊∙ 17
left = degree 16 120

middle : S₊∙ 24 →∙ S₊∙ 17
middle = pinchMultiple 2 (Hopf.σ 8)

right : S₊∙ 31 →∙ S₊∙ 24
right = Hopf.σ 15

module Bracket = Toda.Bracket left middle right

representative : Bracket.LeftNull → Bracket.RightNull → Stem.Representative 15 0
representative = Bracket.representative

Candidate : Type₀
Candidate = Bracket.Candidate

private
  pre : GroupHom (π'Gr 23 (S₊∙ 17)) (π'Gr 30 (S₊∙ 17))
  pre = Pre.With.At.by (Hopf.σ 14) (S₊∙ 17)

abstract
  right-zero : ST.∣ middle ∘∙ right ∣₂ ≡ ST.∣ const∙ (S₊∙ 31) (S₊∙ 17) ∣₂
  right-zero = cong (pre .fst) (sym (pinchMultiple-class 23 2 (Hopf.σ 8)))
    ∙ homPresℤ· pre ST.∣ Hopf.σ 8 ∣₂ (pos 2)
    ∙ Square.twice-marked-composite

module WithPeriod
  (period : pos 240 ℤ[ Hopf.Seven.G 8 ]· ST.∣ Hopf.σ 8 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Seven.G 8))) where

  private
    post : GroupHom (π'Gr 23 (S₊∙ 17)) (π'Gr 23 (S₊∙ 17))
    post = π'∘∙Hom 23 left

  abstract
    left-zero : ST.∣ left ∘∙ middle ∣₂ ≡ ST.∣ const∙ (S₊∙ 24) (S₊∙ 17) ∣₂
    left-zero = cong (post .fst) (sym (pinchMultiple-class 23 2 (Hopf.σ 8)))
      ∙ homPresℤ· post ST.∣ Hopf.σ 8 ∣₂ (pos 2)
      ∙ cong (pos 2 ℤ[ Hopf.Seven.G 8 ]·_) (target-degree (Hopf.σ 7) 120)
      ∙ sym (multiply (Hopf.Seven.G 8) ST.∣ Hopf.σ 8 ∣₂ 2 120) ∙ period

    exists : PT.∥ Candidate ∥₁
    exists = Bracket.from-null-classes left-zero right-zero
