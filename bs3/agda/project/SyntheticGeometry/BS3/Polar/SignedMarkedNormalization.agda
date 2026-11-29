{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SignedMarkedNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.PolygonSemicircles as Polygon
import SyntheticGeometry.BS3.Polar.SignedFold as Fold
import SyntheticGeometry.BS3.Polar.AngularMarkedMaps as Marked
import SyntheticGeometry.BS3.Polar.SemicircleNormalization as Semi
import SyntheticGeometry.BS3.Polar.UniversalAngularNormalization as Universal
import SyntheticGeometry.BS3.Polar.AngularModel as Model

module Normalize (T : TwoPointSets) (C : Type₀) (a : C → C)
  (arc : (s : T .fst) (y : C) → y ≡ a y)
  (tour : Polygon.Arcs.Tour T C a arc)
  (j : J.join Bool (T .fst) ≃ C) (perm : T .fst ≃ T .fst)
  (south-path : a (j .fst (J.inl true)) ≡ j .fst (J.inl false))
  (halves : (s : T .fst) → arc s (j .fst (J.inl true)) ∙ south-path
    ≡ cong (j .fst) (J.push true (perm .fst s) ∙ sym (J.push false (perm .fst s)))) where

  module P = Polygon.Arcs T C a arc
  module W = P.WithTour tour
  module F = Fold.Normalize T C a arc tour j perm south-path halves
  module U = Universal.Construction T
  module M = Marked.Circle T C F.v (a F.v)
  module S = Semi.Normalize T C (P.tour-circle tour) a
    W.polygon-chart W.polygon-north W.polygon-south F.v
  module A = Model.Construction T perm

  original : M.Maps
  original = S.original

  from-inverse : F.InverseMarked → M.Maps
  from-inverse (e , n , s) = U.normalized , compEquiv (invEquiv e) (polar-radius T .fst) ,
    cong (polar-radius T .fst .fst) n , cong (polar-radius T .fst .fst) s

  normalized : M.Maps
  normalized = from-inverse (F.model , retEq F.model north ,
    cong (invEq F.model) south-path ∙ retEq F.model south)

  normalize : original ≡ normalized
  normalize = S.normalize ∙ cong from-inverse F.inverse-marked-path

  node : Bool → C
  node true = F.v
  node false = a F.v
  gauge : (b : Bool) → invEq j (node b) ≡ J.inl b
  gauge true = retEq j (J.inl true)
  gauge false = cong (invEq j) south-path ∙ retEq j (J.inl false)

  canonical : M.Maps
  canonical = U.normalized , compEquiv (invEquiv j) A.angle ,
    (cong (A.angle .fst) (gauge true) ∙ A.endpoint true) ,
    (cong (A.angle .fst) (gauge false) ∙ A.endpoint false)

  private
    R = polar-radius T .fst .fst
    north-reading : cong R (retEq F.model north)
      ≡ cong (A.angle .fst) (gauge true) ∙ A.endpoint true
    north-reading = congFunct R (cong (invEq A.model) (retEq j (J.inl true))) (retEq A.model north)

    south-reading : cong R (cong (invEq F.model) south-path ∙ retEq F.model south)
      ≡ cong (A.angle .fst) (gauge false) ∙ A.endpoint false
    south-reading = cong (cong R) (assoc
        (cong (invEq F.model) south-path)
        (cong (invEq A.model) (retEq j (J.inl false))) (retEq A.model south))
      ∙ congFunct R
        (cong (invEq F.model) south-path ∙ cong (invEq A.model) (retEq j (J.inl false)))
        (retEq A.model south)
      ∙ cong (_∙ A.endpoint false)
        (cong (cong R) (sym (congFunct (invEq A.model)
          (cong (invEq j) south-path) (retEq j (J.inl false)))))

  normalized-to-canonical : normalized ≡ canonical
  normalized-to-canonical i = U.normalized ,
    Σ≡Prop (λ f → isPropIsEquiv f)
      {u = compEquiv (invEquiv F.model) (polar-radius T .fst)}
      {v = compEquiv (invEquiv j) A.angle} refl i , north-reading i , south-reading i

  canonical-normalize : original ≡ canonical
  canonical-normalize = normalize ∙ normalized-to-canonical
