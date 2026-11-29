{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SignedFold where

-- Exact normalization of the existing signed-walk suspension fold.
-- Its full meridian equations, rather than only a degree calculation,
-- determine the inverse angular coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
import SyntheticGeometry.BS3.Polar.PolygonSemicircles as Polygon

module Normalize (T : TwoPointSets) (C : Type₀) (a : C → C)
  (arc : (s : T .fst) (y : C) → y ≡ a y)
  (tour : Polygon.Arcs.Tour T C a arc)
  (j : J.join Bool (T .fst) ≃ C) (perm : T .fst ≃ T .fst)
  (south-path : a (j .fst (J.inl true)) ≡ j .fst (J.inl false))
  (halves : (s : T .fst) → arc s (j .fst (J.inl true)) ∙ south-path
    ≡ cong (j .fst) (J.push true (perm .fst s) ∙ sym (J.push false (perm .fst s)))) where

  module P = Polygon.Arcs T C a arc
  module W = P.WithTour tour
  v = j .fst (J.inl true)

  suspend-perm : Susp (T .fst) ≃ Susp (T .fst)
  suspend-perm = isoToEquiv (IsoType→IsoSusp (equivToIso perm))

  suspension-join : Susp (T .fst) ≃ J.join Bool (T .fst)
  suspension-join = compEquiv Susp≃joinBool (isoToEquiv J.join-comm)

  standard-model : Susp (T .fst) ≃ J.join Bool (T .fst)
  standard-model = compEquiv suspend-perm suspension-join

  model : Susp (T .fst) ≃ C
  model = compEquiv standard-model j

  model-meridian : (s : T .fst) → cong (model .fst) (merid s)
    ≡ cong (j .fst) (J.push true (perm .fst s) ∙ sym (J.push false (perm .fst s)))
  model-meridian s = cong (cong (j .fst))
    (congFunct (J.join-comm .Iso.fun) (sym (J.push (perm .fst s) true)) (J.push (perm .fst s) false))

  fold-homotopy : (x : Susp (T .fst)) → P.polygon-semicircle-fold v x ≡ model .fst x
  fold-homotopy north = refl
  fold-homotopy south = south-path
  fold-homotopy (merid s i) r = compPath→Square
    (sym (lUnit (cong (model .fst) (merid s)))
      ∙ sym (halves s ∙ sym (model-meridian s))) r i

  fold : Susp (T .fst) ≃ C
  fold = P.polygon-semicircle-fold v , P.polygon-semicircles tour v

  fold-path : fold ≡ model
  fold-path = Σ≡Prop (λ f → isPropIsEquiv f) (funExt fold-homotopy)

  inverse-fold : (y : C) → W.polygon-chart v .fst y ≡ invEq model y
  inverse-fold y = cong (λ e → invEq e y) fold-path

  inverse-north : PathP
    (λ r → invEq (fold-path r) v ≡ north)
    (W.polygon-north v) (retEq model north)
  inverse-north r = retEq (fold-path r) north

  inverse-south : PathP
    (λ r → invEq (fold-path r) (south-path r) ≡ south)
    (W.polygon-south v) (retEq model south)
  inverse-south r = retEq (fold-path r) south

  InverseMarked : Type₀
  InverseMarked = Σ[ e ∈ Susp (T .fst) ≃ C ]
    ((invEq e v ≡ north) × (invEq e (a v) ≡ south))

  inverse-marked-path : Path InverseMarked
    (fold , W.polygon-north v , W.polygon-south v)
    (model , retEq model north , cong (invEq model) south-path ∙ retEq model south)
  inverse-marked-path =
    (λ r → fold , W.polygon-north v , lUnit (W.polygon-south v) r)
    ∙ (λ r → fold-path r , retEq (fold-path r) north ,
      cong (invEq (fold-path r)) (λ j → south-path (r ∧ j)) ∙ retEq (fold-path r) south)
