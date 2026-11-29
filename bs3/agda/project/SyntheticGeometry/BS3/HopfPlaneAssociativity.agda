{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.HopfPlaneAssociativity where

-- Associativity extracted from the extension of the actual Hopf family.
-- The argument uses ordinary dependent paths in the suspension family.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.HopfJoin as Hopf

module Construction {ℓ : Level} (X : Pointed ℓ)
  (multiply : typ X → typ X → typ X)
  (left-unit : (x : typ X) → multiply (pt X) x ≡ x)
  (right-unit : (x : typ X) → multiply x (pt X) ≡ x)
  (connected : isConnected 2 (typ X)) where

  module H = Hopf.Construction X multiply left-unit right-unit connected
    using (Family; left)
  open H using (Family)

  Charts : Type ℓ
  Charts = (b : S.Susp (typ X)) (x : Family b) → (Family b , x) ≃∙ X

  module FromCharts (charts : Charts) where
    frame : (b : S.Susp (typ X)) → Family b → typ X ≃ Family b
    frame b x = invEquiv (charts b x .fst)

    naturality : {b c : S.Susp (typ X)} (p : b ≡ c) (x : Family b) (u : typ X)
      → subst Family p (frame b x .fst u) ≡ frame c (subst Family p x) .fst u
    naturality {b = b} p x u = J
      (λ c p → subst Family p (frame b x .fst u) ≡ frame c (subst Family p x) .fst u)
      (substRefl {B = Family} {x = b} (frame b x .fst u)
        ∙ cong (λ z → frame b z .fst u) (sym (substRefl {B = Family} {x = b} x))) p

    meridian : (a x u : typ X)
      → multiply a (frame S.north x .fst u) ≡ frame S.south (multiply a x) .fst u
    meridian a x u = sym (uaβ (H.left a) (frame S.north x .fst u))
      ∙ naturality (S.merid a) x u
      ∙ cong (λ z → frame S.south z .fst u) (uaβ (H.left a) x)

    poles-agree : (x u : typ X) → frame S.north x .fst u ≡ frame S.south x .fst u
    poles-agree x u = sym (left-unit (frame S.north x .fst u))
      ∙ meridian (pt X) x u
      ∙ cong (λ z → frame S.south z .fst u) (left-unit x)

    from-unit : (x u : typ X)
      → multiply x (frame S.north (pt X) .fst u) ≡ frame S.south x .fst u
    from-unit x u = meridian x (pt X) u
      ∙ cong (λ z → frame S.south z .fst u) (right-unit x)

    on-frame : (z x u : typ X)
      → multiply z (multiply x (frame S.north (pt X) .fst u))
       ≡ multiply (multiply z x) (frame S.north (pt X) .fst u)
    on-frame z x u = cong (multiply z) (from-unit x u ∙ sym (poles-agree x u))
      ∙ meridian z x u ∙ sym (from-unit (multiply z x) u)

    associator : (z x y : typ X)
      → multiply z (multiply x y) ≡ multiply (multiply z x) y
    associator z x y =
      cong (λ y → multiply z (multiply x y)) (sym (secEq (frame S.north (pt X)) y))
      ∙ on-frame z x (invEq (frame S.north (pt X)) y)
      ∙ cong (multiply (multiply z x)) (secEq (frame S.north (pt X)) y)

  Plane : Type ℓ
  Plane = P.Pushout (λ (_ : Σ (S.Susp (typ X)) Family) → tt) fst

  module Extension {ℓQ : Level} (Q : Plane → Type ℓQ)
    (on-line : (b : S.Susp (typ X)) → Family b ≃ Q (P.inr b))
    (at-vertex : Q (P.inl tt) ≃ typ X) where

    contraction-chart : (b : S.Susp (typ X)) (x : Family b) → Family b ≃ typ X
    contraction-chart b x = compEquiv (on-line b)
      (compEquiv (substEquiv Q (sym (P.push (b , x)))) at-vertex)

    charts : Charts
    charts b x .fst = compEquiv (contraction-chart b x)
      (invEquiv (H.left (contraction-chart b x .fst x)))
    charts b x .snd =
      cong (invEq (H.left (contraction-chart b x .fst x)))
        (sym (right-unit (contraction-chart b x .fst x)))
      ∙ retEq (H.left (contraction-chart b x .fst x)) (pt X)

    module Derived = FromCharts charts using (associator)
    open Derived using (associator) public
