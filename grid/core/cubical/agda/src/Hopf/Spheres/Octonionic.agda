{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.Octonionic where

open import Hopf.Spheres.Index using (octonionic; Sphere)
import Hopf.Spheres.UnitSections8 as Native
import Hopf.Spheres.OctonionicFromEvaluation as Finite

module T = Finite.T
module Closed = Finite.Given (Native.Octonionic.baseEvaluation (Sphere octonionic))
open Closed public using (module Endpoint; hspace; multiply; family; totalEquiv; fiberChart;
  fibersMerely; northChart; southChart; octonionicHopf)
