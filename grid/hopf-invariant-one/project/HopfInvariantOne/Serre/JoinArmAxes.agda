{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.JoinArmAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout.Base as PO
import Cubical.HITs.Join.Base as Join
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_)
import HopfInvariantOne.Serre.SmashCornerNullValues as NullValues
import HopfInvariantOne.Serre.JoinAxisAlgebra as Alg

private variable ℓ : Level

module Construction (X Y : Pointed ℓ) {A B : Type ℓ} (f : typ X → A) (g : typ Y → B) where
  module V = NullValues.Construction X Y f g
  module N = V.N
  module J = V.J
  F = N.F
  G = N.G
  P = N.P
  f₀ = pt F
  g₀ = pt G
  a₀ = pt J.A∙
  b₀ = pt J.B∙

  raw : typ (Join.join∙ F G) → typ P
  raw z = J.join-to-rebased-fiber .fst z .fst

  lbase = J.U.left .snd
  rbase = J.U.right .snd
  corner-base = pt (X ⋀∙ Y)

  left-axis : (x : typ F) → J.U.left .fst (pt (X ⋀∙ J.B∙)) ≡ raw (Join.inl x)
  left-axis x = cong (J.U.left .fst) (PO.push (PO.inl (x .fst)))
  right-axis : (y : typ G) → J.U.right .fst (pt (J.A∙ ⋀∙ Y)) ≡ raw (Join.inr y)
  right-axis y = cong (J.U.right .fst) (PO.push (PO.inr (y .fst)))
  left-null : (x : typ F) → raw (Join.inl x) ≡ pt P
  left-null x = sym (left-axis x) ∙ lbase
  right-null : (y : typ G) → raw (Join.inr y) ≡ pt P
  right-null y = sym (right-axis y) ∙ rbase

  base-glue : PO.push corner-base ≡ lbase ∙ sym rbase
  base-glue = Alg.base-triangle (PO.push corner-base) (λ i → J.U.glue i .snd)
    ∙ (λ i → lUnit lbase (~ i) ∙ sym (lUnit rbase (~ i)))

  h-edge : (z : typ (X ⋀∙ Y)) → Path (typ P)
    (J.U.left .fst (J.S.vertical-before .fst z))
    (J.U.right .fst (J.S.horizontal-before .fst z))
  h-edge z = PO.push z

  edge : (x : typ F) (y : typ G) → raw (Join.inl x) ≡ raw (Join.inr y)
  edge x y = cong raw (Join.push x y)

  left-zero : (x : typ F) → edge x g₀ ≡ left-null x ∙ sym (right-null g₀)
  left-zero x = J.join-projection-word (x .fst) (pt Y) a₀ (x .snd) b₀ refl
    ∙ cong (λ e → (refl ∙ e) ∙ right) (Alg.homotopy-edge h-edge axis)
    ∙ Alg.axis-edge-normal (PO.push corner-base) lbase rbase base-glue
      (left-axis x) (right-family (f (x .fst))) refl right (left-axis x) (right-axis g₀)
      (sym (rUnit (left-axis x)))
      (Alg.extend-axis right-vertices right-family (x .snd)
        ∙ cong (cong (J.U.right .fst)) (λ i → PO.push (PO.push tt i)))
    where
    axis : corner-base ≡ PO.inr (x .fst , pt Y)
    axis = PO.push (PO.inl (x .fst))
    right-vertices : A → typ P
    right-vertices a = J.U.right .fst (PO.inr (a , pt Y))
    right-family : (a : A) → J.U.right .fst (pt (J.A∙ ⋀∙ Y)) ≡ right-vertices a
    right-family a = cong (J.U.right .fst) (PO.push (PO.inl a))
    right = cong right-vertices (x .snd)

  right-zero : (y : typ G) → edge f₀ y ≡ left-null f₀ ∙ sym (right-null y)
  right-zero y = J.join-projection-word (pt X) (y .fst) a₀ refl b₀ (y .snd)
    ∙ cong (λ e → (left ∙ e) ∙ refl) (Alg.homotopy-edge h-edge axis)
    ∙ Alg.axis-edge-normal (PO.push corner-base) lbase rbase base-glue
      (left-family (g (y .fst))) (right-axis y) left refl (left-axis f₀) (right-axis y)
      (cong (_∙ left) (cong (cong (J.U.left .fst)) (λ i → PO.push (PO.push tt i)))
        ∙ Alg.extend-axis left-vertices left-family (sym (y .snd)))
      (sym (rUnit (right-axis y)))
    where
    axis : corner-base ≡ PO.inr (pt X , y .fst)
    axis = PO.push (PO.inr (y .fst))
    left-vertices : B → typ P
    left-vertices b = J.U.left .fst (PO.inr (pt X , b))
    left-family : (b : B) → J.U.left .fst (pt (X ⋀∙ J.B∙)) ≡ left-vertices b
    left-family b = cong (J.U.left .fst) (PO.push (PO.inr b))
    left = cong left-vertices (sym (y .snd))
