{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierCommonGaugeReconstruction where

-- Reconstruct the entire boundary comparison and complete square+cap
-- image from a supplied pair of endpoint gauges. This is a candidate
-- comparison constructor only: it changes no production gauge choice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Common.Reading input A B e k using (f; marking; image-caps)
  module Source = Common.CircleSource input
    using (circle-boundary; circle-caps; core-mark; caps; complete-caps; module P; module C; module Existing)
  module Target = Common.Common input A B e using (map; leg; marking; reads; caps)
  module I = Induced.Reading input A B e k using (reads; reading; observation; image)

  middle : Bool → Path (S.Susp (S.Susp A)) S.north S.south
  middle b = cong C.f (O.pair (Source.P.Draw.local-edge true (J.inl b))
    (Source.P.Draw.local-edge false (J.inl b)))
  first : (b : Bool) → cong Target.map (Source.C.leg b) ≡ middle b
  first b = cong (cong C.f) (Source.Existing.leg-mark b)
  last : (b : Bool) → middle b ≡ Target.leg b
  last true = I.reads S.north
  last false = I.reads S.south

  module Given (gauge : (b : Bool) → first b ∙ last b ≡ Target.reads b) where
    marking-comparison : cong (T.post C.f) Source.core-mark ∙ C.marking ≡ Target.marking
    marking-comparison = T.fixed-compose first last
      ∙ cong T.fixed-path (funExt gauge)

    circle-composition : C.image-caps ≡ Target.caps
    circle-composition = T.action-compose Source.P.Draw.core C.f Source.core-mark C.marking Source.circle-caps
      ∙ cong (λ p → T.action Target.map p Source.circle-caps) marking-comparison

    complete-image : T.extract {z = I.observation} I.image ≡ Target.caps
    complete-image = T.extract-action C.f (I.reading .snd) Source.P.panel
      ∙ cong (T.action C.f C.marking) Source.complete-caps
      ∙ circle-composition
