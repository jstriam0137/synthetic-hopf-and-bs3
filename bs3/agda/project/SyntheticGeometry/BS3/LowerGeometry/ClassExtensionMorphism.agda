{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism where

-- Restriction and coefficient maps act on the actual homotopy fibers.
-- Both the group projection and the complete vertical double loop are
-- compared with these literal maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class

record ExtensionMap {ℓG ℓH ℓE ℓF ℓA ℓB : Level}
  {G : Group ℓG} {H : Group ℓH}
  (x : ExtensionData G ℓE ℓA) (y : ExtensionData H ℓF ℓB)
  (j : GroupHom G H) : Type (ℓ-max (ℓ-max ℓG ℓH) (ℓ-max (ℓ-max ℓE ℓF) (ℓ-max ℓA ℓB))) where
  field
    map-total : GroupHom (total x) (total y)
    map-coeff : GroupHom (AbGroup→Group (coeff x)) (AbGroup→Group (coeff y))
    map-proj : (s : total x .fst) → proj y .fst (map-total .fst s) ≡ j .fst (proj x .fst s)
    map-vert : (a : coeff x .fst) → map-total .fst (vert x .fst a) ≡ vert y .fst (map-coeff .fst a)
open ExtensionMap public

module Pre {ℓG ℓH ℓZ : Level} {G : Group ℓG} {H : Group ℓH}
  (j : GroupHom G H) {Z : Type ℓZ} (level-Z : isOfHLevel 4 Z) (f : EM.EM₁ H → Z) where
  private
    induced = EMP.inducedFun-EM₁ j
    pull = f ∘ induced
    module X = Class.Extension G Z level-Z pull using (Total; Coefficient; project; projects; vertical; module K)
    module Y = Class.Extension H Z level-Z f using
      (Total; Coefficient; project; projects; vertical; classifying-loops; module K)
    x = FromClass.bundle G Z level-Z pull
    y = FromClass.bundle H Z level-Z f

  raw : X.K.E → Y.K.E
  raw (a , p) = induced a , p
  hom : GroupHom X.Total Y.Total
  hom = cong raw , makeIsGroupHom (cong-∙ raw)
  projects : (s : X.Total .fst) → Y.project .fst (hom .fst s) ≡ j .fst (X.project .fst s)
  projects s = invEq (congEquiv (isoToEquiv (Y.classifying-loops .fst)))
    (Y.projects (hom .fst s) ∙ cong (cong induced) (sym (X.projects s)))
  vertical : (a : X.Coefficient .fst) → hom .fst (X.vertical .fst a) ≡ Y.vertical .fst a
  vertical a = refl

  restriction : ExtensionMap x y j
  map-total restriction = hom
  map-coeff restriction = idGroupHom
  map-proj restriction = projects
  map-vert restriction = vertical

module Post {ℓG ℓZ ℓT : Level} (G : Group ℓG) {Z : Type ℓZ} {T : Type ℓT}
  (level-Z : isOfHLevel 4 Z) (level-T : isOfHLevel 4 T)
  (f : EM.EM₁ G → Z) (u : Z → T) where
  private
    module X = Class.Extension G Z level-Z f using (Total; Coefficient; project; projects; vertical; module K)
    module Y = Class.Extension G T level-T (u ∘ f) using
      (Total; Coefficient; project; projects; vertical; classifying-loops; module K)
    x = FromClass.bundle G Z level-Z f
    y = FromClass.bundle G T level-T (u ∘ f)

  raw : X.K.E → Y.K.E
  raw (a , p) = a , cong u p
  hom : GroupHom X.Total Y.Total
  hom = cong raw , makeIsGroupHom (cong-∙ raw)
  coefficient : GroupHom X.Coefficient Y.Coefficient
  coefficient = cong (cong u) , makeIsGroupHom (cong-∙ (cong u))
  projects : (s : X.Total .fst) → Y.project .fst (hom .fst s) ≡ X.project .fst s
  projects s = invEq (congEquiv (isoToEquiv (Y.classifying-loops .fst)))
    (Y.projects (hom .fst s) ∙ sym (X.projects s))
  vertical : (a : X.Coefficient .fst)
    → hom .fst (X.vertical .fst a) ≡ Y.vertical .fst (coefficient .fst a)
  vertical a = refl

  postcomposition : ExtensionMap x y idGroupHom
  map-total postcomposition = hom
  map-coeff postcomposition = coefficient
  map-proj postcomposition = projects
  map-vert postcomposition = vertical
