{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCapRoute where

-- Factor the actual normalized north cap projection through its exact
-- common-circle route. No pointwise hemisphere-image proof is imported.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCircleComparison as Circle
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Circle.Reading input A B e k
  module I = C.M.I
  module M = C.M.M

  Cell : Type₀
  Cell = Canonical.SquareAt {A = A} S.north
  start : Cell
  start = C.M.send (C.Src.P.panel .fst S.north)
  finish : Cell
  finish = C.N.native-north
  route : start ≡ finish
  route = sym (cong C.M.send C.Src.circle-image) ∙ C.core-step
    ∙ sym C.plane-step ∙ cong C.NP.read-north (C.N.P.image true) ∙ C.N.north-adjust

  caps : transportRefl (I.image .fst S.north)
      ∙ (cong C.M.cap-cell C.C.complete-image ∙ cong C.M.cap-cell C.N.from-common)
    ≡ transportRefl (I.image .fst S.north) ∙ M.image-cell S.north ∙ route
  caps = cong (transportRefl (I.image .fst S.north) ∙_) C.comparison

