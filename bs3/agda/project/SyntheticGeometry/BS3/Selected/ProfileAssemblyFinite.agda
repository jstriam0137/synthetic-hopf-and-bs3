{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.ProfileAssemblyComponents as Parts
import SyntheticGeometry.BS3.Selected.ProfileAssemblyNorthTarget as North
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthTarget as South
import SyntheticGeometry.BS3.Selected.ProfileAssemblyNorthOutgoing as NorthOut
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthOutgoing as SouthOut
import SyntheticGeometry.BS3.Selected.PoleCompatibilityFaceNorth as NorthEnds
import SyntheticGeometry.BS3.Selected.PoleCompatibilityFaceSouth as SouthEnds
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module At (k : Real) where
  private
    e = idEquiv Real
    input = Signed.literal-input
    module N = North.At input Real Real e k using (d; c)
    module S = South.At input Real Real e k using (d; c)
    module NE = NorthEnds.Reading.At input Real Real e k N.d N.c using (top; bottom)
    module SE = SouthEnds.Reading.At input Real Real e k S.d S.c using (top; bottom)
  north : Parts.At.NF.ComponentAt k T.incoming → (edge : T.Edge) → Parts.At.NF.ComponentAt k edge
  north g T.top = NE.top
  north g T.bottom = NE.bottom
  north g T.outgoing = NorthOut.Reading.outgoing input Real Real e k
  north g T.incoming = g

  south : Parts.At.SF.ComponentAt k T.incoming → (edge : T.Edge) → Parts.At.SF.ComponentAt k edge
  south g T.top = SE.top
  south g T.bottom = SE.bottom
  south g T.outgoing = SouthOut.Reading.outgoing input Real Real e k
  south g T.incoming = g

profile : ((k : Real) → Parts.At.NF.ComponentAt k T.incoming)
  → ((k : Real) → Parts.At.SF.ComponentAt k T.incoming)
  → BR.marked ≡ Actual.actual-longitude
profile n s = Parts.profile (λ k → At.north k (n k)) (λ k → At.south k (s k))
