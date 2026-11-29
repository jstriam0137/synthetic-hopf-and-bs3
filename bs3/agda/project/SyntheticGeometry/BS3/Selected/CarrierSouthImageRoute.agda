{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthImageRoute where

-- Factor the actual south image through its exact equatorial residual.
-- This scope needs only the image construction and its pole unit law.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizationUnit as Unit
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.PathRouteFactor as Factor

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Q = Equator.Reading input A B e k
  module U = Unit.Reading input A B e k
  module M = Q.M
  module I = Q.I
  module F = Q.F

  Cell : Type₀
  Cell = Canonical.SquareAt {A = A} S.south
  start : Cell
  start = E.mapped M.f (I.reads S.north) (I.reads S.south)
    (I.reads S.south) (I.reads S.north) (M.Source.panel .fst S.south)
  finish : Cell
  finish = M.At.native S.south

  inner : (d : F.ImageData) → Q.Calibration d
    → E.mapped M.f (I.reads S.north) (I.reads S.south)
        (I.reads S.south) (M.final-read S.south) (M.Source.panel .fst S.south)
      ≡ finish
  inner d c = cong (E.change (I.reads S.north) (I.reads S.south)
        (I.reads S.south) (M.final-read S.south))
      (E.map-change M.f M.Source.north-mark M.Source.south-mark refl
        (M.Source.reflected-mark S.south) (M.Source.raw S.south))
    ∙ E.compose-change (cong (cong M.f) M.Source.north-mark)
      (cong (cong M.f) M.Source.south-mark) refl
      (cong (cong M.f) (M.Source.reflected-mark S.south))
      (I.reads S.north) (I.reads S.south) (I.reads S.south) (M.final-read S.south) F.raw
    ∙ (λ t → E.change (Q.Ends.north t) (Q.Ends.south t) (c .fst t) (c .snd t) F.raw)
    ∙ F.ImageData.cell d

  route : start ≡ finish
  route = U.south-tail ∙ inner F.equatorial Q.equatorial-calibration
  pointwise : Q.H.image S.south
    ≡ transportRefl (I.image .fst S.south) ∙ M.image-cell S.south ∙ route
  pointwise = Q.complete-image
    ∙ Factor.normalize (transportRefl (I.image .fst S.south))
      (M.image-cell S.south) U.south-tail (M.normalized-cell S.south)
      (inner F.equatorial Q.equatorial-calibration) U.south

