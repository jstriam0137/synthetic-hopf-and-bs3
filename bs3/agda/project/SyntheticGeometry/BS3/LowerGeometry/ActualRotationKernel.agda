{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualRotationKernel where

-- Closed kernel facts for the actual unmarked octahedral frame family.
-- The local order-two input is produced by the actual spin calculation.
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.LowerGeometry.RotationKernel as Kernel
import SyntheticGeometry.BS3.LowerGeometry.ActualSpinFrames as Spin

module Based (t : F.FramesAt C.origin) where
  module Family = Kernel.Family R.rotation-group F.FramesAt F.frames-at-connected t
    using (q; onto; kernel-fiber; module WithTwo)
  open Family public using (q; onto; kernel-fiber)
  module Produced = Family.WithTwo (Spin.local-pi-two C.origin t)
    using (kernel-two; only; exponent)
  open Produced public
