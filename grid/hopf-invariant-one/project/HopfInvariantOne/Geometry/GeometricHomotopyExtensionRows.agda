{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricHomotopyExtensionRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.GeometricHomotopyRows as Core
import HopfInvariantOne.Geometry.HomotopyGeometricLinearity as Extension
import HopfInvariantOne.Geometry.HomotopyGeometricExtension as Bare

module Window (base w : ℕ) (room : w ≤ base) where
  open Core.Window base w room public using (module T; module O; module Layer)
  module Pair {h : ℕ} {X : Pointed₀} (t : T.Tower (2 + h) X) where
    open Core.Window.Pair base w room {h = h} {X = X} t public using (d; module First; module Next)
    private
      module H = Bare.Window.Row base w room (t .fst) Next.Z Next.A.k Next.A.ample using (Values; module By)
    Values = H.Values
    module From (values : Values) where
      private module F = Extension.Window.Row.From base w room (t .fst) Next.Z Next.A.k Next.A.ample values using (map; module In)
      Hₛ : O.Map First.row Next.row
      O.Map.at Hₛ = F.map
      O.Map.linear Hₛ = F.In.linear
      bare : (j : Fin (EMCoordinates.count First.A.L.L)) → let r = First.A.L.offset j in
        O.Map.at Hₛ r (First.A.L.within j) .fst (First.A.Coordinate.coordinate j) ≡ values j
      bare = H.By.bare values
