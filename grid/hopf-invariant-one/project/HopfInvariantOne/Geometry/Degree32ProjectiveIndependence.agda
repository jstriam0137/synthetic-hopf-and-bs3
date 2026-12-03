{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveIndependence where

import HopfInvariantOne.Geometry.ProjectiveTripleTensor as Tensor
import HopfInvariantOne.Geometry.Degree32ProjectiveRowDetection as Detect

private module T = Tensor.At 32 using (basis; observe; named; self; different)
module Projective = Detect.With T.basis T.observe T.named T.self T.different
  using (module Row; independent; spans; lower)
open Projective public
