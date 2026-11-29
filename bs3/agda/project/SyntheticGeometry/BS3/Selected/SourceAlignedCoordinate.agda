{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.SourceAlignedCoordinate where

-- The selected cursor is compared with the CURRENT public inverse of
-- loop_BS3, after the explicit source-aligned coordinate migration.
-- Hence final attaching/product statements use that public coordinate,
-- not an independently substituted sphere self-equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.SyntheticS3Delooping as D
import SyntheticGeometry.BS3.TorusFiber as Transport
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.Selected.OrbitTorusReading as Reading
import SyntheticGeometry.BS3.Selected.ProjectiveCriterion as Criterion
import SyntheticGeometry.BS3.Selected.CayleyDicksonAttachment as Attaching
import SyntheticGeometry.BS3.Selected.HopfFromAgreement as Hopf

module Vertex = Criterion.PlaneVertex D.BS3∙ D.Family D.total-contractible D.fiber-point
  P.inl refl (λ _ → idEquiv _)
  (transportRefl D.fiber-point)
  using (selected; ProjectedProduct; from-projected-product; projective-translation;
    translation-north; from-product; criterion)

module T = Transport.Family D.Family D.point D.fiber-point D.total-contractible
  using (transport-equiv)

private
  strip : (x : S₊ 3)
    → Vertex.selected .fst .fst x
      ≡ invEq (T.transport-equiv D.point) (Reading.selected-cover .fst .fst x)
  strip x = sym (rUnit (invEq (T.transport-equiv D.point) (Reading.selected-cover .fst .fst x)))

  readback : (x : S₊ 3) → D.loops-sphere .fst .fst (Vertex.selected .fst .fst x) ≡ x
  readback x = cong (invEq (Reading.selected-cover .fst))
      (cong (T.transport-equiv D.point .fst) (strip x)
        ∙ secEq (T.transport-equiv D.point) (Reading.selected-cover .fst .fst x))
    ∙ retEq (Reading.selected-cover .fst) x

comparison : (x : S₊ 3)
  → D.sphere-to-loops .fst .fst x ≡ Vertex.selected .fst .fst x
comparison x = isoFunInjective (equivToIso (D.loops-sphere .fst)) _ _
  (secEq (D.loops-sphere .fst) x ∙ sym (readback x))

pointed-comparison : ≃∙map D.sphere-to-loops ≡ ≃∙map Vertex.selected
pointed-comparison = →∙Homogeneous≡ (isHomogeneousPath D.BS3 refl) (funExt comparison)

module Attachment = Attaching.Construction D.BS3∙ D.sphere-to-loops
  using (Product; Null; Agreement; attaching; null-from-product; agreement-from-null)
open Attachment using (Product; Null; Agreement; attaching) public
open Vertex using (ProjectedProduct) public

product-from-projected : ProjectedProduct → Product
product-from-projected p a x = comparison (Stage.sphere3-multiply a x)
  ∙ Vertex.from-projected-product p a x
  ∙ cong₂ _∙_ (sym (comparison a)) (sym (comparison x))

attaching-null : ProjectedProduct → Null
attaching-null p = Attachment.null-from-product (product-from-projected p)
multiplication-agrees : ProjectedProduct → Agreement
multiplication-agrees p = Attachment.agreement-from-null (attaching-null p)

module FromProjected (p : ProjectedProduct) where
  module End = Hopf.Construction D.BS3∙ D.sphere-to-loops
    using (Associative; associator; Package; from-comparison; module Build)
  product : Product
  product = product-from-projected p
  associate : End.Associative
  associate = End.associator product
  package : End.Package
  package = End.from-comparison product
  module Geometry = End.Build product associate
    using (octonion-product; octonion-left-unit; octonion-right-unit;
      Family; total; projection; base-fiber; all-fibers; inclusion; module Plane)
  open Geometry public
