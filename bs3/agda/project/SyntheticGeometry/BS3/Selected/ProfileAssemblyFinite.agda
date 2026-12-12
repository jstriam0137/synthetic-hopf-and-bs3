{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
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

-- Assemble the four edges before specializing the signed motion and chart.
module Edges (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module N = North.At input A B e k using (d; c; module Parts)
    module S = South.At input A B e k using (d; c; module Parts)
    module NE = NorthEnds.Reading.At input A B e k N.d N.c using (top; bottom)
    module SE = SouthEnds.Reading.At input A B e k S.d S.c using (top; bottom)

  north : N.Parts.AtEdge T.incoming → (edge : T.Edge) → N.Parts.AtEdge edge
  north g T.top = NE.top
  north g T.bottom = NE.bottom
  north g T.outgoing = NorthOut.Reading.outgoing input A B e k
  north g T.incoming = g

  south : S.Parts.AtEdge T.incoming → (edge : T.Edge) → S.Parts.AtEdge edge
  south g T.top = SE.top
  south g T.bottom = SE.bottom
  south g T.outgoing = SouthOut.Reading.outgoing input A B e k
  south g T.incoming = g

module At (k : Real) = Edges Signed.literal-input Real Real (idEquiv Real) k using (north; south)

profile : ((k : Real) → Parts.At.NF.ComponentAt k T.incoming)
  → ((k : Real) → Parts.At.SF.ComponentAt k T.incoming)
  → BR.marked ≡ Actual.actual-longitude
profile n s = Parts.profile (λ k → At.north k (n k)) (λ k → At.south k (s k))
