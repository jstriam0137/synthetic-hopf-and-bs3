{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenCofiberPrimitiveRead where

import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType public using (Reading)
import HopfInvariantOne.Geometry.DegreeSixteenNativeOperationRead as Native
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadTransport as Cof

reading : Reading
reading = Cof.from Native.reading
exists : PT.∥ Reading ∥₁
exists = PT.∣ reading ∣₁
