{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SignedSphereNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.PolygonSemicircles as Polygon
import SyntheticGeometry.BS3.Polar.SignedMarkedNormalization as Signed
import SyntheticGeometry.BS3.Polar.AngularMarkedMaps as Angular
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as Marked
import SyntheticGeometry.BS3.Polar.CanonicalMarkedCharts as Canonical
import SyntheticGeometry.BS3.Polar.EndpointMarks as Ends

module Normalize (T : TwoPointSets) (C : Type₀) (a : C → C)
  (arc : (s : T .fst) (y : C) → y ≡ a y)
  (tour : Polygon.Arcs.Tour T C a arc)
  (j : J.join Bool (T .fst) ≃ C) (perm : T .fst ≃ T .fst)
  (south-path : a (j .fst (J.inl true)) ≡ j .fst (J.inl false))
  (halves : (s : T .fst) → arc s (j .fst (J.inl true)) ∙ south-path
    ≡ cong (j .fst) (J.push true (perm .fst s) ∙ sym (J.push false (perm .fst s))))
  {X : Type₀} (cap : X ≃ J.join (T .fst) C) (src : Bool → X)
  (positive : cap .fst (src true) ≡ J.inr (j .fst (J.inl true)))
  (negative : cap .fst (src false) ≡ J.inr (a (j .fst (J.inl true)))) where

  module S = Signed.Normalize T C a arc tour j perm south-path halves
  module M = Angular.Circle T C S.F.v (a S.F.v)
  module MS = M.Sphere cap src positive negative
  module JH = Marked.Join (T .fst)
  module K = Canonical.Construction T perm
  module KF = K.From src

  cap-marked : Marked.Hom src (λ b → J.inr (S.node b))
  cap-marked = cap , λ { true → positive ; false → negative }

  inverse-marked : Marked.Hom S.node (λ b → J.inl b)
  inverse-marked = invEquiv j , S.gauge

  geometric : Marked.Hom src K.normal
  geometric = Marked.compose cap-marked (JH.on-equivalence inverse-marked)

  original : MS.M.Maps
  original = MS.on-sphere S.original
  normalized : MS.M.Maps
  normalized = KF.marked geometric

  private
    embed : Marked.Hom src (Ends.endpoint K.index) → MS.M.Maps
    embed h = K.index , h

    composed : MS.M.Maps
    composed = K.index , Marked.compose cap-marked
      (JH.on-equivalence (Marked.compose inverse-marked K.angular))

    marks-agree : MS.on-sphere S.canonical .snd .snd ≡ composed .snd .snd
    marks-agree = funExt (λ { true → refl ; false → refl })

    agrees : MS.on-sphere S.canonical ≡ composed
    agrees i = K.index , composed .snd .fst , marks-agree i

    reassociate : composed ≡ normalized
    reassociate = cong embed
      (cong (Marked.compose cap-marked) (JH.composition inverse-marked K.angular)
        ∙ sym (Marked.associative cap-marked (JH.on-equivalence inverse-marked) K.post))

  normalize : original ≡ normalized
  normalize = cong MS.on-sphere S.canonical-normalize ∙ agrees ∙ reassociate
