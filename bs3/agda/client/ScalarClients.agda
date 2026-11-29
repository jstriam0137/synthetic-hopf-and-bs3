{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module ScalarClients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetBeta as North
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetWord as NorthWord
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetBeta as South
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetWord as SouthWord

module NorthEdges (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private module H = North.Reading input A B e k
  private module E = NorthWord.Reading input A B e k

  top : H.projected T.top ≡ E.At.word T.top
  top = H.top

  bottom : H.projected T.bottom ≡ E.At.word T.bottom
  bottom = H.bottom

  outgoing : H.projected T.outgoing ≡ E.At.word T.outgoing
  outgoing = H.outgoing

  incoming : H.projected T.incoming ≡ E.At.word T.incoming
  incoming = H.incoming

module SouthEdges (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private module H = South.Reading input A B e k
  private module E = SouthWord.Reading input A B e k

  top : H.projected T.top ≡ E.At.word T.top
  top = H.top

  bottom : H.projected T.bottom ≡ E.At.word T.bottom
  bottom = H.bottom

  outgoing : H.projected T.outgoing ≡ E.At.word T.outgoing
  outgoing = H.outgoing

  incoming : H.projected T.incoming ≡ E.At.word T.incoming
  incoming = H.incoming
