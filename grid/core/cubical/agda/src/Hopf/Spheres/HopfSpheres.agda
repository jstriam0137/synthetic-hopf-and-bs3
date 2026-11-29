{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.HopfSpheres where

open import Hopf.Spheres.Index using (octonionic; Sphere)
import Hopf.Spheres.HopfSpheresFromEvaluation as Family
import Hopf.Spheres.UnitSections8 as Readback

open Family public using (raw; unit)
open Family.WithEvaluationData (Readback.Octonionic.baseEvaluation (Sphere octonionic)) public
  using (divideLeft; divideRight; module At)
