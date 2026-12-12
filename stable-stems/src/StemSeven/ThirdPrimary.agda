{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdPrimary where

-- The part of the third stem needed here. The 3-primary information
-- about the quaternionic class plays no role in this statement.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TripledStem public using (q; chart)
open import StemSeven.TripleTop using (Triples)
import StemSeven.TripledStem as Bound
import StemSeven.TripleEight as Eight
import CayleyDicksonOrder as Order

a : π' 8 (S₊∙ 5)
a = pos 3 ℤ[ π'Gr 7 (S₊∙ 5) ]· ST.∣ suspMap 6 q ∣₂

abstract
  covers : Triples a
  covers = Eight.On.cyclic Order.G Order.x Order.period Order.twelve-nonzero Bound.bound
