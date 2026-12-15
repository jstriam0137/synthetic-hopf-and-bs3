{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedCompanionMoore where

-- A marked order-two subgroup of pi_24 of C(16 : S^20 -> S^20).
-- Its collapse is the actual eta cube. The class is independent of the
-- eta nullhomotopy, so mere existence suffices to define it canonically.
-- This does not claim that its sigma-extension image in stem 11 is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HigherStems.CompanionMoore public using
  (Moore; G; representative; collapse-representative; twice-representative;
   nonzero-representative; independent; value; value-representative; twice;
   nonzero; collapse-value; image; image-representative; four-through-marked;
   module Companion; module C)
import HigherStems.OrderTwoSubgroup as Subgroup

private module Marked = Subgroup.At G value twice nonzero

marked-subgroup : GroupHom (ℤGroup/ 2) G
marked-subgroup = Marked.hom

subgroup-injective : isMono marked-subgroup
subgroup-injective = Marked.distinct

subgroup-at-one : fst marked-subgroup (1 , tt) ≡ value
subgroup-at-one = Marked.at-one
