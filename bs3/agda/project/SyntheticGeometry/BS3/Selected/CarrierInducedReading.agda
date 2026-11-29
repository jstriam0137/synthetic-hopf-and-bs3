{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierInducedReading where

-- A complete source reading whose leg gauges are extracted from the
-- actual relative carrier comparison.  Its whole normalized image,
-- including both caps, is the image of the canonical source disk.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.ConeImage as Image
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.CarrierAxisReading as Axis
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.OuterColumns as O
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Panel.Motion input
    using (leg; panel; module Read; module Draw; module Chart)
  module Original = Source.Chart A B e k
    using (value; value-read; map; reads; reading; image)
  module F = Fixed.Motion input B k using (equator-outgoing; module At; module E; module D)
  module L = U.Longitude A B e using (read2; edge)
  module Ax = Axis.Reading input A B e k using (module At)

  reads : (i : Interval) → cong Original.map (Source.leg i)
    ≡ S.merid (Canonical.chamber (invEq e k) i)
  reads i = cong (cong L.read2) (F.At.outgoing (Panel.index i))
    ∙ L.edge (Original.value i) ∙ cong S.merid (Original.value-read i)

  north-reading : reads S.north ≡ Original.reads S.north
  north-reading = cong
      (λ p → cong (cong L.read2) p ∙ L.edge (J.inl true) ∙ refl)
      (F.equator-outgoing true)
    ∙ cong (cong (cong L.read2) (congFunct F.E.chart p q) ∙_)
      (sym (rUnit (L.edge (J.inl true))))
    ∙ sym (Functor.with-tail F.E.chart L.read2 p q (Ax.At.end true))
    ∙ sym (Ax.At.reads-direct true)
    where
    p = O.Shape.outgoing (F.D.shape (J.inl true)) true
    q = sym (O.Shape.outgoing (F.D.shape (J.inl true)) false)

  south-reading : reads S.south ≡ Original.reads S.south
  south-reading = cong
      (λ p → cong (cong L.read2) p ∙ L.edge (J.inl false) ∙ refl)
      (F.equator-outgoing false)
    ∙ cong (cong (cong L.read2) (congFunct F.E.chart p q) ∙_)
      (sym (rUnit (L.edge (J.inl false))))
    ∙ sym (Functor.with-tail F.E.chart L.read2 p q (Ax.At.end false))
    ∙ sym (Ax.At.reads-direct false)
    where
    p = O.Shape.outgoing (F.D.shape (J.inl false)) true
    q = sym (O.Shape.outgoing (F.D.shape (J.inl false)) false)


  observation : Reader.Observation (S.Susp (S.Susp A))
  observation = S.north , S.south ,
    (λ i → S.merid (Canonical.chamber (invEq e k) i))
  reading : Source.Read.Charts observation
  reading = Original.map , λ t → S.north , S.south , (λ i → reads i t)

  reading-comparison : reading ≡ Original.reading
  reading-comparison = Source.Read.unique observation reading Original.reading

  image : Reader.Panels observation
  image = Source.Read.action reading Source.panel
  complete-image-comparison : image ≡ Original.image
  complete-image-comparison = cong (λ r → Source.Read.action r Source.panel) reading-comparison

  canonical-image : Canonical.Send.normalize (invEq e k) image
    ≡ Canonical.Send.send-panel (invEq e k) (Canonical.disk-contr .fst)
  canonical-image = Image.Image.disk-image Source.Draw.carrier-contractible
    Source.leg (invEq e k) reading Source.panel

