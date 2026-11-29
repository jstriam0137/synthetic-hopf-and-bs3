{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetBeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
open import Cubical.Data.Sigma using (fst)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetWord as Scalar
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTopBeta as Top
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarBottomBeta as Bottom
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarOutgoingBeta as Outgoing
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarIncomingBeta as Incoming

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module H = Target.Reading input A B e k using (core; plane; projection)
  module E = Scalar.Reading input A B e k using (module At)
  projected : (j : T.Edge) → cong (λ f → f j) (fst H.core)
    ≡ cong (λ f → f j) (fst H.plane)
  projected j = cong (cong (λ frame → frame j)) H.projection

  top : projected T.top ≡ E.At.word T.top
  top = Top.Reading.comparison input A B e k

  bottom : projected T.bottom ≡ E.At.word T.bottom
  bottom = Bottom.Reading.comparison input A B e k

  outgoing : projected T.outgoing ≡ E.At.word T.outgoing
  outgoing = Outgoing.Reading.comparison input A B e k

  incoming : projected T.incoming ≡ E.At.word T.incoming
  incoming = Incoming.Reading.comparison input A B e k
