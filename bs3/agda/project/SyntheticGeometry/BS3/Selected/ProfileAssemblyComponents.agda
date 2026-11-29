{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.ProfileAssemblyNorthTarget as North
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthTarget as South
import SyntheticGeometry.BS3.Selected.ProfileAssemblyNorth as N
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouth as S
import SyntheticGeometry.BS3.Selected.ProfileAssemblyRoutes as Routes
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual

module At (k : Real) where
  module X = North.At Signed.literal-input Real Real (idEquiv Real) k
    using (module Parts)
  module Y = South.At Signed.literal-input Real Real (idEquiv Real) k
    using (module Parts)
  module NF = X.Parts renaming (AtEdge to ComponentAt; assemble-edges to join)
  module SF = Y.Parts renaming (AtEdge to ComponentAt; assemble-edges to join)

profile : ((k : Real) (edge : T.Edge) → At.NF.ComponentAt k edge)
  → ((k : Real) (edge : T.Edge) → At.SF.ComponentAt k edge)
  → BR.marked ≡ Actual.actual-longitude
profile north south = Routes.profile
  (λ k → N.At.compare Signed.literal-input Real Real (idEquiv Real) k
    (At.NF.join k (north k)))
  (λ k → S.At.compare Signed.literal-input Real Real (idEquiv Real) k
    (At.SF.join k (south k)))
