{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenNativeOperationRead where

import HopfInvariantOne.Geometry.DegreeSixteenProjectiveFunctional as F
import HopfInvariantOne.Geometry.DegreeSixteenProjectivePrimitiveInput as Input

open Input.From F.raw F.top F.zero-prefix public using (reading)
