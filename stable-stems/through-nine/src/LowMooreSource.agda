{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreSource where

-- The two primary inputs of Toda's low Moore construction. We use 9
-- on both cyclic groups. This is the identity on the 2-primary part
-- and kills the 3-primary part.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import StableStems.QuaternionicBoundary using (six-three)
open import StableStems.Third using (generator; third-stem; third-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.ThirdMap as Degree
import LowMoore
import Toda

module Four = LowMoore.Space 4 4
module Eight = LowMoore.Space 4 8
K = Eight.M
top : K →∙ S₊∙ 6
top = Eight.top

private
  G₆ = π'Gr 5 (S₊∙ 3)
  G₈ = π'Gr 7 (S₊∙ 5)
  module C = Chart 11 G₆ six-three
  module D = Chart 23 G₈ (third-stem 0)

ν′ : fst G₆
ν′ = pos 9 ℤ[ G₆ ]· C.generator

ν₅ : S₊∙ 8 →∙ S₊∙ 5
ν₅ = pinchMultiple 9 (generator 0)

abstract
  mark₅ : ∣ ν₅ ∣₂ ≡ pos 9 ℤ[ G₈ ]· ∣ generator 0 ∣₂
  mark₅ = sym (pinchMultiple-class 7 9 (generator 0))

  four : pos 4 ℤ[ G₆ ]· ν′ ≡ 1π' 6
  four = sym (multiply G₆ C.generator 4 9) ∙ multiply G₆ C.generator 3 12
    ∙ cong (pos 3 ℤ[ G₆ ]·_) (C.period C.generator) ∙ rUnitℤ· G₆ (pos 3)

  twice : ¬ (pos 2 ℤ[ G₆ ]· ν′ ≡ 1π' 6)
  twice p = snotz (C.detect 18 (multiply G₆ C.generator 2 9 ∙ p))

  primary : ∣ ν₅ ∣₂ ≡ pos 9 ℤ[ G₈ ]· D.generator
  primary = mark₅ ∙ cong (pos 9 ℤ[ G₈ ]·_) (sym (third-stem-at-one 0))

  eight : pos 8 ℤ[ G₈ ]· ∣ ν₅ ∣₂ ≡ 1π' 8
  eight = cong (pos 8 ℤ[ G₈ ]·_) primary ∙ sym (multiply G₈ D.generator 8 9)
    ∙ multiply G₈ D.generator 3 24 ∙ cong (pos 3 ℤ[ G₈ ]·_) (D.period D.generator)
    ∙ rUnitℤ· G₈ (pos 3)

  fourth : ¬ (pos 4 ℤ[ G₈ ]· ∣ ν₅ ∣₂ ≡ 1π' 8)
  fourth p = snotz (D.detect 36 (multiply G₈ D.generator 4 9
    ∙ cong (pos 4 ℤ[ G₈ ]·_) (sym primary) ∙ p))

private module Co = Toda.Triple (idfun∙ (S₊∙ 5)) Eight.degree ν₅

private
  agrees : top ≡ Co.projection
  agrees = ΣPathP (funExt (λ { (P.inl tt) → refl ; (P.inr x) → refl ; (P.push y i) → refl }) , refl)

record Coextension : Type₀ where
  field
    v : S₊∙ 9 →∙ K
    lift-v : top ∘∙ v ≡ suspMap 7 ν₅

abstract
  coextension : PT.∥ Coextension ∥₁
  coextension = PT.map (λ q → record { v = Co.coextension q ;
    lift-v = cong (_∘∙ Co.coextension q) agrees ∙ Co.lift q })
    (Iso.fun ST.PathIdTrunc₀Iso (Degree.scale Eight.degree (pos 8) Eight.mark ∣ ν₅ ∣₂ ∙ eight))
