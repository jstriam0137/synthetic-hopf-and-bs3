{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPanelImage where

-- Exact comparison between the induced complete source-panel action and
-- the directly normalized carrier.  The three remaining geometric mark
-- bindings are explicit module arguments.  This module does not assert
-- the final selected profile or the equality of the two target cap paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Panel.Motion input
  module Original = Source.Chart A B e k
  module I = Induced.Reading input A B e k
  module F = Fixed.Motion input B k
  module N = Normalization.Construction input B
  module L = U.Longitude A B e
  ch = Canonical.chamber (invEq e k)
  f = Original.map

  image-cell : (i : Interval) → I.image .fst i
    ≡ E.mapped f (I.reads S.north) (I.reads S.south)
      (I.reads i) (I.reads (mirror i)) (Source.panel .fst i)
  image-cell i = sym (substCommSlice Reader.Panels
    (λ z → R.Oriented (z .snd .snd S.north) (z .snd .snd S.south)
      (z .snd .snd i) (z .snd .snd (mirror i)))
    (λ z d → d .fst i) (I.reading .snd) (Reader.map-panel f Source.panel))

  final-read : (i : Interval) → cong f (Source.leg (mirror i))
    ≡ S.merid (S.invSusp (ch i))
  final-read i = I.reads (mirror i)
    ∙ cong S.merid (Canonical.mirror-natural (invEq e k) i)

  normalized-cell : (i : Interval)
    → Canonical.Send.normalize (invEq e k) I.image .fst i
      ≡ E.mapped f (I.reads S.north) (I.reads S.south)
        (I.reads i) (final-read i) (Source.panel .fst i)
  normalized-cell i = cong
      (E.change refl refl refl (cong S.merid (Canonical.mirror-natural (invEq e k) i)))
      (image-cell i)
    ∙ E.extend-two (I.reads S.north) (I.reads S.south)
      (I.reads i) (I.reads (mirror i)) refl
      (cong S.merid (Canonical.mirror-natural (invEq e k) i))
      (R.map-square f (Source.panel .fst i))
    ∙ (λ t → E.change (I.reads S.north) (I.reads S.south)
      (rUnit (I.reads i) (~ t)) (final-read i)
      (R.map-square f (Source.panel .fst i)))

  module At (i : Interval) where
    q = Panel.index i
    value = Original.value i
    cal = Original.value-read i
    module Image = F.At q
    out = L.edge value ∙ cong S.merid cal
    last = L.edge (L.Native.mirror value)
      ∙ cong S.merid (L.reflected value ∙ cong S.invSusp cal)
    north = cong (cong L.read2) N.north ∙ L.edge (J.inl true)
    south = cong (cong L.read2) N.south ∙ L.edge (J.inl false)
    incoming = cong (cong L.read2) (Image.incoming ∙ N.reflected value) ∙ last

    native : Canonical.SquareAt (ch i)
    native = E.mapped L.read2 (L.edge (J.inl true)) (L.edge (J.inl false))
      out last (N.direct value (F.P.columns value))

    raw-image : E.change north south (I.reads i) incoming (R.map-square f (Source.raw i))
      ≡ native
    raw-image = sym
      (cong (E.change (L.edge (J.inl true)) (L.edge (J.inl false)) out last)
        (E.map-change L.read2 N.north N.south Image.outgoing
          (Image.incoming ∙ N.reflected value)
          (R.map-square F.E.chart (Source.raw i)))
      ∙ E.compose-change (cong (cong L.read2) N.north) (cong (cong L.read2) N.south)
        (cong (cong L.read2) Image.outgoing)
        (cong (cong L.read2) (Image.incoming ∙ N.reflected value))
        (L.edge (J.inl true)) (L.edge (J.inl false)) out last
        (R.map-square f (Source.raw i)))
      ∙ cong (E.mapped L.read2 (L.edge (J.inl true)) (L.edge (J.inl false)) out last)
        Image.direct-image

  module Bindings
    (north : cong (cong f) Source.north-mark ∙ I.reads S.north ≡ At.north S.north)
    (south : cong (cong f) Source.south-mark ∙ I.reads S.south ≡ At.south S.south)
    (reflected : (i : Interval)
      → cong (cong f) (Source.reflected-mark i) ∙ final-read i ≡ At.incoming i) where

    image : (i : Interval) → Canonical.Send.normalize (invEq e k) I.image .fst i
      ≡ At.native i
    image i = normalized-cell i
      ∙ cong (E.change (I.reads S.north) (I.reads S.south) (I.reads i) (final-read i))
        (E.map-change f Source.north-mark Source.south-mark refl (Source.reflected-mark i)
          (Source.raw i))
      ∙ E.compose-change (cong (cong f) Source.north-mark) (cong (cong f) Source.south-mark)
        refl (cong (cong f) (Source.reflected-mark i))
        (I.reads S.north) (I.reads S.south) (I.reads i) (final-read i)
        (R.map-square f (Source.raw i))
      ∙ (λ t → E.change (north t) (south t) (lUnit (I.reads i) (~ t)) (reflected i t)
        (R.map-square f (Source.raw i)))
      ∙ At.raw-image i

