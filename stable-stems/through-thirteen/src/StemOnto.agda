{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemOnto where

-- The complete odd part of stem thirteen and the Moore lift.
-- StemFull still supplies the marked product and the degree-17 fibre.
import StemFull
open import ThirteenPrimary public using
  (odd-chart; odd-mark; split; marked; projection; reads-one; criterion;
   module Odd; module Binary)
open import ThirteenOddSurjection public using (odd; multiple; integral; binary)
import JamesBinaryDescent
import ThirteenOddSpheres
import ThirteenConePrimary
import ThirteenBinaryImage
import ChangScalar
open import RimProjection public using (complete; projection-live)
import StemComplete
import TwelfthSummary

-- The witnesses for the earlier charts are simultaneous.
twelfth : TwelfthSummary.Coordinates
twelfth = StemComplete.coordinates complete
