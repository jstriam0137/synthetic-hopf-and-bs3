{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.HopfTwoPrimary where

-- The two-primary test uses only the pointed projection and its cofiber square.
-- No choice escapes propositional truncation and no stem order is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (isProp≤; ≤-refl)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
import StemThree.LowFirstStage as First
import StemThree.LowSecondStage as Second
import StemThree.LowSpan24 as Span
import StemThree.LowTwelveNonzero as Low
import StemThree.SphereThomSqFour as Thom
import StemThree.QuaternionicSuspension as Suspension

module On (h : S₊∙ 7 →∙ S₊∙ 4) (witness : Witness.Witness (cofib∙ (h .fst)) 4 4 ≤-refl) where
  private
    module Cone = Thom.WithWitness h witness
    module Susp = Suspension.On h

  private
    w : Witness.Witness (cofib∙ (Cone.f .fst)) 20 4 (16 , refl)
    w = subst (Witness.Witness (cofib∙ (Cone.f .fst)) 20 4)
      (isProp≤ (Cone.D.bound 16) (16 , refl)) Cone.suspended-witness

  abstract
    twelve-f-nonzero : ¬ (pos 12 ℤ[ π'Gr 22 (S₊∙ 20) ]· ST.∣ Cone.f ∣₂ ≡ 1π' 23)
    twelve-f-nonzero killed = PT.rec isProp⊥ (λ r →
      PT.rec isProp⊥ (λ s → Low.At.On.nonzero r s (Span.At.span r) Cone.f w killed)
        (Second.At.exists r)) First.exists

    literal-is-witness : Susp.literal 16 ≡ Cone.f
    literal-is-witness = refl

    twelve-x-nonzero : ¬ (pos 12 ℤ[ π'Gr 7 (S₊∙ 5) ]· Susp.suspended-class ≡ 1π' 8)
    twelve-x-nonzero killed = twelve-f-nonzero
      (cong (λ f → pos 12 ℤ[ π'Gr 22 (S₊∙ 20) ]· ST.∣ f ∣₂) (sym literal-is-witness)
        ∙ Susp.annihilation-transfers 15 (pos 12) killed)
