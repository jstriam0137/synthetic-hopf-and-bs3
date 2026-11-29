{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerActionDiagram where

-- The actual Euler action as a complete longitude diagram.  All four
-- vertices, all four weighted edges and the full mixed square are kept.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.Join2 as J2
import SyntheticGeometry.BS3.Selected.Join2Calibration as V
import SyntheticGeometry.BS3.Selected.LongitudeDiagram as Longitude
open import SyntheticGeometry.BS3.Selected.ProjectedDiamond using (AC; BD; BC; AD)
import SyntheticGeometry.BS3.Selected.EulerHopfInput as I
import SyntheticGeometry.BS3.Selected.EulerPolePaths as Col
import SyntheticGeometry.BS3.Selected.EulerWeightedRows as Row

module L = Longitude.Shape C
open J2.Data

raw : J2.Data C C C C (S.Susp C)
raw = I.actual-diagram

private
  positive-mark = cong Col.pole (Col.flip-reading true)
  negative-mark = cong Col.pole (Col.flip-reading false)
  module Corners = V.Corners raw
    (λ _ _ → S.north) (λ _ _ → S.south) (λ _ _ → S.south) (λ _ _ → S.north)
    (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → positive-mark) (λ _ _ → negative-mark)
    using (rebase; path)
  corners : J2.Data C C C C (S.Susp C)
  corners = Corners.rebase

labels : L.Labels
labels (AC , a , b , c) = multiply (conjugate (multiply a (conjugate b))) (I.read (Jn.inl true))
labels (BD , a , b , d) = multiply (conjugate (multiply a (conjugate b))) (I.read (Jn.inl false))
labels (BC , a , c , d) = I.read
  (Col.R.A.rotate (multiply a a) (I.longitude (I.ratio c d)))
labels (AD , b , c , d) = I.read
  (Col.R.A.rotate (multiply (conjugate b) (conjugate b))
    (Jn.join→ Col.R.flip (λ v → v) (I.longitude (I.ratio c d))))

private
  left-reading : (a c d : C) → left-edge corners a c d ≡ S.merid (labels (BC , a , c , d))
  left-reading a c d = V.at-id (left-edge raw a c d) ∙ Row.real-edge a c d
  right-reading : (b c d : C) → right-edge corners b c d ≡ sym (S.merid (labels (AD , b , c , d)))
  right-reading b c d = V.formula positive-mark negative-mark (right-edge raw b c d)
    ∙ Row.imaginary-edge b c d
  lower-reading : (c a b : C) → lower-edge corners c a b ≡ S.merid (labels (AC , a , b , c))
  lower-reading c a b = V.from-id (lower-edge raw c a b) positive-mark ∙ Col.marked-edge a b true
  upper-reading : (d a b : C) → upper-edge corners d a b ≡ sym (S.merid (labels (BD , a , b , d)))
  upper-reading d a b = V.from-id (upper-edge raw d a b) negative-mark ∙ Col.marked-edge a b false
  module Edges = V.Edges corners
    (λ a c d → S.merid (labels (BC , a , c , d)))
    (λ b c d → sym (S.merid (labels (AD , b , c , d))))
    (λ c a b → S.merid (labels (AC , a , b , c)))
    (λ d a b → sym (S.merid (labels (BD , a , b , d))))
    left-reading right-reading lower-reading upper-reading using (normalize; path)

diagram : L.Diagram
diagram = labels , interchange Edges.normalize

identification : raw ≡ L.data-of diagram
identification = Corners.path ∙ Edges.path

computes : (a x : Jn.join C C) → J2.evaluate (L.data-of diagram) a x ≡ I.action a x
computes a x = cong (λ r → J2.evaluate r a x) (sym identification) ∙ I.actual-evaluates a x
