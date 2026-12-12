{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SqTwo where

-- The test map for the degree-28 comparison. Only the complex Hopf
-- bundle is used here. Its total space is identified with S³ in Cubical.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat.Order using (≤-refl; isProp≤; <→≢)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.HopfInvariant.HopfMap using (S¹Hopf)
open import Cubical.Homotopy.Group.Pi3S2 using (IsoTotalSpaceJoin')
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
import StemSeven.TopWitness as Top

private
  module H = Thom.SphereFamily 0 2 (<→≢ (0 , refl)) north S¹Hopf
    (idEquiv (S₊ 1)) (isoToEquiv IsoTotalSpaceJoin')
  module S = Iter.SphereMap 2 1 H.projection

  abstract
    base : SqW.Witness (cofib∙ H.projection) 2 2 ≤-refl
    base = Top.On.witness (cofib∙ H.projection) 1 PT.∣ H.classes ∣₁

  module D = S.Square 2 2 ≤-refl base

η : S₊∙ 28 →∙ S₊∙ 27
η = S.pointed 24

abstract
  witness : SqW.Witness (cofib∙ (fst η)) 27 2 (25 , refl)
  witness = subst (SqW.Witness (cofib∙ (fst η)) 27 2)
    (isProp≤ (D.bound 25) (25 , refl)) (D.persists 25)
