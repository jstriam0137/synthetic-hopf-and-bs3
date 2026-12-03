{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialBandQuotient where

-- The quotient between two nested selected polynomial subgroups is
-- the actual subgroup supported on the complementary band of basis
-- monomials. The equivalence is built from explicit split projections.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialSelection as Selection
import HopfInvariantOne.Algebra.PolynomialFilteredMap as FilteredMap
import HopfInvariantOne.Algebra.SplitImageQuotient as Split

module Construction (I : Type₀) (low upper : FCM.FreeComMonoid I → Bool)
  (contained : (m : FCM.FreeComMonoid I) → low m ≡ true → upper m ≡ true) where
  module S = Selection.Construction I
  module P = S.Presentation
  module C = P.C
  module R = CommRingStr (CP.PolynomialRing I .snd)

  band : FCM.FreeComMonoid I → Bool
  band m = not (low m) and upper m

  module Low = S.Subset low
  module Middle = S.Subset upper
  module High = S.Subset band

  select-compose : (a b : FCM.FreeComMonoid I → Bool) (x : CP.PolynomialRing I .fst)
    → S.select a .fst (S.select b .fst x) ≡ S.select (λ m → a m and b m) .fst x
  select-compose a b x = cong P.decode
    (cong (S.S.select a .fst) (P.encode-decode (S.S.select b .fst (P.encode .fst x)))
      ∙ S.S.select-compose a b (P.encode .fst x))

  select-cong : (a b : FCM.FreeComMonoid I → Bool) → ((m : FCM.FreeComMonoid I) → a m ≡ b m)
    → (x : CP.PolynomialRing I .fst) → S.select a .fst x ≡ S.select b .fst x
  select-cong a b equal x = cong P.decode (S.S.select-cong a b equal (P.encode .fst x))

  select-none : (x : CP.PolynomialRing I .fst) → S.select (λ _ → false) .fst x ≡ R.0r
  select-none x = cong P.decode (S.S.select-none (P.encode .fst x))

  private
    right-of-and : (a b : Bool) → a and b ≡ true → b ≡ true
    right-of-and false b selected = Empty.rec (false≢true selected)
    right-of-and true b selected = selected

    conditional-partition : (a b : Bool) → (a ≡ true → b ≡ true) → (x : S.S.Total .fst)
      → S.S.conditional a .fst x C.+ S.S.conditional (not a and b) .fst x ≡ S.S.conditional b .fst x
    conditional-partition false false implication x = C.+IdR C.0r
    conditional-partition false true implication x = C.+IdL x
    conditional-partition true false implication x = Empty.rec (false≢true (implication refl))
    conditional-partition true true implication x = C.+IdR x

    band-low-disjoint : (a b : Bool) → (not a and b) and a ≡ false
    band-low-disjoint false false = refl
    band-low-disjoint false true = refl
    band-low-disjoint true false = refl
    band-low-disjoint true true = refl

  band-contained : (m : FCM.FreeComMonoid I) → band m ≡ true → upper m ≡ true
  band-contained m = right-of-and (not (low m)) (upper m)

  coefficient-partition : (x : S.S.Total .fst)
    → S.S.select low .fst x C.+ S.S.select band .fst x ≡ S.S.select upper .fst x
  coefficient-partition = S.S.hom-agreement S.S.Total
    (addGroupHom S.S.Total S.S.Total (S.S.select low) (S.S.select band)) (S.S.select upper)
    (λ m b → conditional-partition (low m) (upper m) (contained m) (P.base m b))

  partition : (x : Middle.Group .fst)
    → S.select low .fst (x .fst) R.+ S.select band .fst (x .fst) ≡ x .fst
  partition x = cong P.decode (coefficient-partition (P.encode .fst (x .fst))) ∙ Middle.fixed x

  module Embedding (keep : FCM.FreeComMonoid I → Bool)
    (inside : (m : FCM.FreeComMonoid I) → keep m ≡ true → upper m ≡ true) where
    module Map = FilteredMap.Construction I I keep upper idGroupHom
    module Restricted = Map.Restriction
      (λ m chosen → S.select-excluded (λ z → not (upper z)) m (cong not (inside m chosen)))
    open Restricted public using (restrict)

  module HighEmbedding = Embedding band band-contained
  module LowEmbedding = Embedding low contained

  highProjection : AbGroupHom Middle.Group High.Group
  highProjection = compGroupHom Middle.inclusion High.project

  lowProjection : AbGroupHom Middle.Group Low.Group
  lowProjection = compGroupHom Middle.inclusion Low.project

  highSection : AbGroupHom High.Group Middle.Group
  highSection = HighEmbedding.restrict

  high-section : (y : High.Group .fst) → highProjection .fst (highSection .fst y) ≡ y
  high-section = High.retract

  module WithInclusion (lowInclusion : AbGroupHom Low.Group Middle.Group)
    (inclusion-underlying : (x : Low.Group .fst) → lowInclusion .fst x .fst ≡ x .fst) where

    high-annihilates-low : (x : Low.Group .fst)
      → highProjection .fst (lowInclusion .fst x) ≡ AbGroupStr.0g (High.Group .snd)
    high-annihilates-low x = kerGroup≡ High.discard
      (cong (S.select band .fst) (inclusion-underlying x)
       ∙ cong (S.select band .fst) (sym (Low.fixed x))
       ∙ select-compose band low (x .fst)
       ∙ select-cong (λ m → band m and low m) (λ _ → false)
           (λ m → band-low-disjoint (low m) (upper m)) (x .fst)
       ∙ select-none (x .fst))

    private
      cancel-difference : (a b : CP.PolynomialRing I .fst) → (a R.+ b) R.- b ≡ a
      cancel-difference a b = sym (R.+Assoc a b (R.- b))
        ∙ cong (R._+_ a) (R.+InvR b) ∙ R.+IdR a

    decomposition : (x : Middle.Group .fst)
      → lowInclusion .fst (lowProjection .fst x)
        ≡ AbGroupStr._-_ (Middle.Group .snd) x (highSection .fst (highProjection .fst x))
    decomposition x = kerGroup≡ Middle.discard
      (inclusion-underlying (lowProjection .fst x)
       ∙ sym (cancel-difference (S.select low .fst (x .fst)) (S.select band .fst (x .fst)))
       ∙ cong (R._- S.select band .fst (x .fst)) (partition x))

    module Result = Split.Construction Low.Group Middle.Group High.Group
      lowInclusion highProjection highSection (lowProjection .fst)
      high-annihilates-low high-section decomposition
    open Result public using (equivalence; quotientProject; quotientProjectHom; quotientSection; project-section; section-project)
