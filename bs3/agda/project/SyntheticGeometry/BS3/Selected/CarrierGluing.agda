{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierGluing where

-- Gluing criterion for the actual selected longitude.  A complete
-- reading of one contractible carrier is retained for each hemisphere.
-- Equality of the induced north and south caps is an explicit input;
-- neither a pointwise square comparison nor target truncation replaces it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real; C)
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.ConeImage as Cone
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Panel
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.BRDiskImage as Disk

private variable ℓX : Level

module FromCone {X : Type ℓX} (contractible : isContr X)
  {n s : X} (leg : Interval → n ≡ s)
  (panel : Reader.Panels (n , s , leg)) where
  module Read = Reader.Reader contractible leg
  module Canonical = Panel.Canonical Real

  Reading : Real → Type ℓX
  Reading k = Read.Charts (S.north , S.south , λ i → S.merid (Panel.chamber k i))

  module Images (reading : (k : Real) → Reading k)
    (output : (z : C) → BR.MarkedSquare z)
    (image : (k : Real) (i : Interval)
      → Panel.Send.normalize k (Read.action (reading k) panel) .fst i
        ≡ output (Panel.chamber k i)) where

    source : (k : Real) → Canonical.G.OnArc k
    source k = Panel.Send.normalize k (Read.action (reading k) panel)

    cap-north : Real → output S.north ≡ Panel.north
    cap-north k = sym (image k S.north) ∙ source k .snd .fst

    cap-south : Real → output S.south ≡ Panel.south
    cap-south k = sym (image k S.south) ∙ source k .snd .snd

    module Matching
      (north-agrees : (k : Real) → cap-north k ≡ cap-north S.north)
      (south-agrees : (k : Real) → cap-south k ≡ cap-south S.north) where

      relative : Canonical.G.Relative
      relative = output , cap-north S.north , cap-south S.north

      restriction : (k : Real) → Canonical.G.restrict relative k ≡ source k
      restriction k = R.Sections.fixed-path
        (λ i → BR.MarkedSquare (Panel.chamber k i)) S.north S.south Panel.north Panel.south
        (Canonical.G.restrict relative k) (source k)
        (λ i → sym (image k i)) (north-agrees k) (south-agrees k)

      source-disk : (k : Real) → source k ≡ Panel.Send.send-panel k (Panel.disk-contr .fst)
      source-disk k = Cone.Image.disk-image contractible leg k (reading k) panel

      relative-canonical : relative ≡ Canonical.canonical
      relative-canonical = Canonical.G.paste relative Canonical.canonical λ k →
        restriction k ∙ source-disk k ∙ sym (Canonical.canonical-panel k)

      full-relative-comparison : Disk.actual ≡ relative
      full-relative-comparison = Disk.relative-canonical ∙ sym relative-canonical

      compare : BR.marked ≡ output
      compare = cong fst full-relative-comparison

      at-longitude : (z : C) → BR.marked z ≡ output z
      at-longitude z = cong (λ f → f z) compare
