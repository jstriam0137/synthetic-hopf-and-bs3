{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SemicircleNormalization where

-- The complete marked angular normalization is a path of data.  It
-- carries both endpoint rays and the actual half-turn equation through
-- the common-signs equivalence and then through the universal change
-- of coefficient base point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp
import Cubical.HITs.Truncation as Tr
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.CircleTruncation
import SyntheticGeometry.BS3.Polar.Semicircles as Semi
import SyntheticGeometry.BS3.Polar.AngularMarkedMaps as Marked
import SyntheticGeometry.BS3.Polar.UniversalAngularNormalization as Universal

module Normalize (T : TwoPointSets) (C : Type₀) (circle : CircleModel C)
  (a : C → C) (chart : (y : C) → C ≃ Susp (T .fst))
  (at-north : (y : C) → chart y .fst y ≡ north)
  (at-south : (y : C) → chart y .fst (a y) ≡ south) (v : C) where

  module S = Semi.Signed T C circle a chart at-north at-south
  module M = Marked.Circle T C v (a v)
  module U = Universal.Construction T
  open M using (Maps)

  angle : (E : S.Cap∙ ≃∙ S.Coeff∙)
    → C ≃ polar-circle (T , E .fst .fst Tr.∣ south ∣ₕ)
  angle E = compEquiv (equator-at-poles C circle)
    (compEquiv (congEquiv (E .fst)) (compPathlEquiv (sym (E .snd))))

  Cross : (E : S.Cap∙ ≃∙ S.Coeff∙) → Type₀
  Cross E = polar-halfturn T ∙ S.read-meridian E v ≡ S.read-meridian E (a v)

  north-ray : S.read-meridian (S.signs-at v) v ≡ meridian (polar-origin T) north
  north-ray = S.chart-meridian v v ∙ cong (meridian (polar-origin T)) (at-north v)
  south-ray : S.read-meridian (S.signs-at v) (a v) ≡ meridian (polar-origin T) south
  south-ray = S.chart-meridian v (a v) ∙ cong (meridian (polar-origin T)) (at-south v)

  chosen-cross : Cross (S.signs-at v)
  chosen-cross = cong (polar-halfturn T ∙_) north-ray
    ∙ S.halfturn-crosses ∙ sym south-ray

  original : Maps
  original = M.raw S.polar-semicircle-chart (S.polar-semicircle-antipode v)

  chosen : Maps
  chosen = M.raw (angle (S.signs-at v)) chosen-cross

  choose-anchor : original ≡ chosen
  choose-anchor i = M.raw (angle (S.common-at v i))
    (subst-filler Cross (sym (S.common-at v)) chosen-cross (~ i))

  universal-marked : U.Total → Maps
  universal-marked (k , e , c) = (k , e .fst north , e .fst south , c) ,
    compEquiv (chart v) e , cong (e .fst) (at-north v) , cong (e .fst) (at-south v)

  normalized : Maps
  normalized = universal-marked (U.b , U.finish)

  normalize : original ≡ normalized
  normalize = choose-anchor
    ∙ M.reset (angle (S.signs-at v)) (meridian (polar-origin T) north)
      (meridian (polar-origin T) south) S.halfturn-crosses north-ray south-ray
    ∙ M.functions
      (U.k , meridian (polar-origin T) north , meridian (polar-origin T) south , S.halfturn-crosses)
      (angle (S.signs-at v)) (compEquiv (chart v) (U.start .fst))
      (S.chart-meridian v)
      (cong (meridian (polar-origin T)) (at-north v))
      (cong (meridian (polar-origin T)) (at-south v))
    ∙ cong universal-marked U.universal-path
