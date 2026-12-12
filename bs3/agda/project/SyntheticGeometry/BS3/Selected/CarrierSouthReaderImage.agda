{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthReaderImage where

-- The exact actual south reader, as a complete four-edge normalizer
-- image followed by its retained raw cell comparison. This is the
-- second-map image used in the source/core composition diagram.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthImageRoute as Route
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
open import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad using (edge-path)
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image
import SyntheticGeometry.BS3.Selected.SquareRebaseIdentityImage as Identity
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module L = Route.Reading input A B e k
    using (inner; finish; module M; module I; module F; module Q)
  module M = L.M using (f; final-read; module Source; module At)
  module Source = M.Source using (n; s; leg; north-mark; south-mark; reflected-mark; raw)
  module At = M.At using (north; south)
  module I = L.I using (reads)
  module F = L.F using (raw; ImageData; module ImageData)
  module Q = L.Q using (Calibration; module Ends)
  module Ends = Q.Ends using (north; south)

  source-raw : T.Frame Source.n Source.s
  source-raw = T.quad (Source.north-mark i0) (Source.south-mark i0)
    (Source.leg S.south) (Source.reflected-mark S.south i0)
  source-fixed : T.Frame Source.n Source.s
  source-fixed = T.quad (Source.leg S.north) (Source.leg S.south)
    (Source.leg S.south) (Source.leg S.north)
  source : source-raw ≡ source-fixed
  source t = T.quad (Source.north-mark t) (Source.south-mark t)
    (Source.leg S.south) (Source.reflected-mark S.south t)

  target-fixed : T.Frame {X = S.Susp (S.Susp A)} S.north S.south
  target-fixed = T.quad (S.merid S.north) (S.merid S.south)
    (S.merid S.south) (S.merid S.north)
  target : (d : F.ImageData) → T.map M.f source-raw ≡ target-fixed
  target d = edge-path
    (At.north S.south) (At.south S.south)
    (F.ImageData.outgoing d) (F.ImageData.incoming d)
  after : T.map M.f source-fixed ≡ target-fixed
  after t T.top = I.reads S.north t
  after t T.bottom = I.reads S.south t
  after t T.outgoing = I.reads S.south t
  after t T.incoming = M.final-read S.south t

  face : (d : F.ImageData) → Q.Calibration d
    → cong (T.map M.f) source ∙ after ≡ target d
  face d c t j T.top = Ends.north t j
  face d c t j T.bottom = Ends.south t j
  face d c t j T.outgoing = c .fst t j
  face d c t j T.incoming = c .snd t j

  raw : T.Fill source-raw
  raw = Source.raw S.south
  image : (d : F.ImageData) → Q.Calibration d
    → T.read M.f after (T.change source raw) ≡ T.change (target d) F.raw
  image d c = Image.image M.f source (target d) refl after
    (face d c ∙ lUnit (target d)) raw F.raw (transportRefl F.raw)

  reader : (d : F.ImageData) → Q.Calibration d
    → T.read M.f after (T.change source raw) ≡ L.finish
  reader d c = image d c ∙ F.ImageData.cell d

  exact : (d : F.ImageData) (c : Q.Calibration d) → reader d c ≡ L.inner d c
  exact d c = cong (_∙ F.ImageData.cell d)
      (Identity.simplify M.f source (target d) after (face d c) raw)
    ∙ sym (assoc first (second ∙ third) (F.ImageData.cell d))
    ∙ cong (first ∙_) (sym (assoc second third (F.ImageData.cell d)))
    where
    first = cong (T.change after) (T.map-change M.f source raw)
    second = T.compose-change (cong (T.map M.f) source) after F.raw
    third = cong (λ p → T.change p F.raw) (face d c)
