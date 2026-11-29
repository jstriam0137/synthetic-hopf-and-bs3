{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.ClutchingIntoProjectivePlane where

-- The extension is the tautological bundle on the actual second path-
-- projective stage, pulled back along the displayed attaching equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as Join
import SyntheticGeometry.PathProjective as Projective
import SyntheticGeometry.BS3.ClutchingLine as Line
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.HopfPlaneClutching as Clutch
import SyntheticGeometry.BS3.HopfPlaneAssociativity as Associativity

module Construction {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B)
  (multiply : typ X → typ X → typ X)
  (left-unit : (x : typ X) → multiply (pt X) x ≡ x)
  (right-unit : (x : typ X) → multiply x (pt X) ≡ x)
  (connected : isConnected 2 (typ X))
  (product : (x y : typ X) → e .fst .fst (multiply x y) ≡ e .fst .fst x ∙ e .fst .fst y) where

  module H = Hopf.Construction X multiply left-unit right-unit connected using (Family)
  module C = Clutch.Construction X B e multiply left-unit right-unit connected product
    using (Plane; classifier; fiber-coordinate)
  module L = Line.Construction X B e using (line; classifier; over)
  module Q = Projective.Projective (typ B) (pt B)
    using (HP; principal; Total; projection; inclusion; module Successor)
  module A = Associativity.Construction X multiply left-unit right-unit connected using (module Extension)
  open C using (Plane) public

  classifier-agreement : (b : S.Susp (typ X)) → C.classifier b ≡ L.classifier b
  classifier-agreement S.north = refl
  classifier-agreement S.south = refl
  classifier-agreement (S.merid a i) = refl

  line-fiber : (b : S.Susp (typ X)) → H.Family b ≃ Q.principal 1 (L.line .fst b)
  line-fiber b = compEquiv (C.fiber-coordinate b)
    (substEquiv (λ z → pt B ≡ z) (classifier-agreement b ∙ sym (L.over b)))

  total : Σ (S.Susp (typ X)) H.Family ≃ Q.Total 1
  total = Σ-cong-equiv L.line line-fiber

  private
    attach : Plane ≃ P.Pushout (Q.projection 1) (λ _ → tt)
    attach = compEquiv
      (P.pushoutEquiv (λ _ → tt) fst (λ _ → tt) (Q.projection 1)
        total (idEquiv Unit) L.line refl refl)
      (P.symPushout (λ _ → tt) (Q.projection 1))

  map-to-plane : Plane ≃ Q.HP 2
  map-to-plane = compEquiv attach (invEquiv (Q.Successor.successor 1))

  on-line : (b : S.Susp (typ X))
    → map-to-plane .fst (P.inr b) ≡ Q.inclusion 1 (L.line .fst b)
  on-line b = retEq (Q.Successor.successor 1) (Q.inclusion 1 (L.line .fst b))

  vertex : Q.HP 2
  vertex = pt B , Join.inr refl
  on-vertex : map-to-plane .fst (P.inl tt) ≡ vertex
  on-vertex = retEq (Q.Successor.successor 1) vertex

  bundle : Plane → Type ℓB
  bundle z = Q.principal 2 (map-to-plane .fst z)

  extends : (b : S.Susp (typ X)) → H.Family b ≃ bundle (P.inr b)
  extends b = compEquiv (line-fiber b) (substEquiv (Q.principal 2) (sym (on-line b)))

  vertex-chart : bundle (P.inl tt) ≃ typ X
  vertex-chart = compEquiv (substEquiv (Q.principal 2) on-vertex) (invEquiv (e .fst))

  module Derived = A.Extension bundle extends vertex-chart using (charts; associator)
  open Derived renaming (charts to plane-charts; associator to plane-associator) public
