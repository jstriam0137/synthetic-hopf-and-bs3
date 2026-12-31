{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNineStable where

-- Double the entire octonionic summand before stabilization.
-- The result has zero binary projection in degree eighteen.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherBinary using (module Stem18)
open import NuStarPrimary using (module P)
open import SeparatedQuotients using (bounded)
open import SuspensionComposition using (iterate; module Post)
open import HopfWitnesses using (σ)
open import EighteenSevenEta using (stable)
open import EighteenNineBound using (E₉)
import OctonionicTransfer
open OctonionicTransfer.At 24 using (A₉; U; put; put₉)
open import SuspensionThrough using (split)
import EighteenProductBound as Prod
import NuStarPrimary as Primary
import IndexedSuspensions as I
import StemSeven.Signs as Signs
import EighteenSigmaBound as Bound
open IsGroupHom

private
  module B = Bound.For P.binary (bounded 6 P.binary (λ x → Stem18.exponent (fst P.binary x)))
    using (sigma)
  late = iterate 26 8 37
  after = iterate 27 9 36
  next = iterate 25 14 38

  abstract
    raised : (u : fst U) → fst late (fst put₉ u) ≡ fst Bound.post (fst next u)
    raised u = sym (I.Classes.unpack 63 45 (fst (iterate 25 7 38) (fst put u))
      (fst late (fst put₉ u)) (split 25 7 1 37 (fst put u))) ∙ Post.natural 25 14 7 σ 38 u

    step : (x : fst A₉) → fst late x ≡ fst after (fst E₉ x)
    step x = I.Classes.unpack 63 45 (fst late x) (fst after (fst E₉ x)) (split 26 8 1 36 x)

abstract
  twice : (u : fst U) → isInKer stable (pos 2 ℤ[ A₉ ]· fst put₉ u)
  twice u = cong (fst P.binary) (homPresℤ· late (fst put₉ u) (pos 2)
    ∙ cong (pos 2 ℤ[ Prod.X ]·_) (raised u)
    ∙ Signs.At.double Prod.X (fst Bound.post (fst next u)))
    ∙ B.sigma (fst next u)

  fourth : (u : fst U) → isInKer stable (pos 4 ℤ[ A₉ ]· fst put₉ u)
  fourth u = cong (fst stable) (multiply A₉ (fst put₉ u) 2 2)
    ∙ homPresℤ· stable (pos 2 ℤ[ A₉ ]· fst put₉ u) (pos 2)
    ∙ cong (pos 2 ℤ[ Primary.A ]·_) (twice u) ∙ rUnitℤ· Primary.A (pos 2)

  through : (x y : fst A₉) → fst E₉ x ≡ fst E₉ y → fst stable x ≡ fst stable y
  through x y p = cong (fst P.binary) (step x ∙ cong (fst after) p ∙ sym (step y))

  gone : (x : fst A₉) → isInKer E₉ x → isInKer stable x
  gone x p = cong (fst P.binary) (step x ∙ cong (fst after) p ∙ pres1 (snd after))
    ∙ pres1 (snd P.binary)
