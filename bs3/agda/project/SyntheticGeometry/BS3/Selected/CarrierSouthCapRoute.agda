{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCapRoute where

-- Factor the actual normalized south cap projection through its exact
-- common-circle route. No pointwise hemisphere-image proof is imported.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCircleComparison as Circle
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Circle.Reading input A B e k
  module I = C.M.I
  module M = C.M.M

  Cell : Type₀
  Cell = Canonical.SquareAt {A = A} S.south
  start : Cell
  start = C.M.send (C.Src.P.panel .fst S.south)
  finish : Cell
  finish = C.N.native-south
  route : start ≡ finish
  route = sym (cong C.M.send C.Src.circle-to-section) ∙ C.core-step
    ∙ sym C.plane-step ∙ cong C.NP.read-south (C.N.P.image false) ∙ C.N.south-adjust

  caps : transportRefl (I.image .fst S.south)
      ∙ (cong C.M.cap-cell C.C.complete-image ∙ cong C.M.cap-cell C.N.from-common)
    ≡ transportRefl (I.image .fst S.south) ∙ M.image-cell S.south ∙ route
  caps = cong (transportRefl (I.image .fst S.south) ∙_) C.comparison

