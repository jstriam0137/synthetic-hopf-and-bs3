{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.Product where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base
open import SyntheticGeometry.Cellular.Realization

private
  variable
    ℓ : Level

-- Product with a fixed parameter type preserves the actual attachment,
-- including its path constructor. This is a geometric product theorem,
-- rather than an equality of vertex maps.
module _ {X : Type ℓ} (D : Attachment X) (Y : Type ℓ) where
  open Attachment D

  product-attachment : Attachment (X × Y)
  Attachment.Cell product-attachment = Cell × Y
  Attachment.Boundary product-attachment (c , y) = Boundary c
  Attachment.attach product-attachment (c , y) b = attach c b , y

  product-forward : Stage.Realization D × Y → Stage.Realization product-attachment
  product-forward (inl x , y) = inl (x , y)
  product-forward (inr c , y) = inr (c , y)
  product-forward (push (c , b) i , y) = push ((c , y) , b) i

  product-backward : Stage.Realization product-attachment → Stage.Realization D × Y
  product-backward (inl (x , y)) = inl x , y
  product-backward (inr (c , y)) = inr c , y
  product-backward (push ((c , y) , b) i) = push (c , b) i , y

  product-section : (z : Stage.Realization product-attachment)
    → product-forward (product-backward z) ≡ z
  product-section (inl (x , y)) = refl
  product-section (inr (c , y)) = refl
  product-section (push ((c , y) , b) i) = refl

  product-retraction : (z : Stage.Realization D × Y)
    → product-backward (product-forward z) ≡ z
  product-retraction (inl x , y) = refl
  product-retraction (inr c , y) = refl
  product-retraction (push (c , b) i , y) = refl

  realization-product-Iso : Iso (Stage.Realization D × Y)
    (Stage.Realization product-attachment)
  realization-product-Iso =
    iso product-forward product-backward product-section product-retraction

  realization-product : (Stage.Realization D × Y) ≃ Stage.Realization product-attachment
  realization-product = isoToEquiv realization-product-Iso

  first-coordinate : Stage.Realization product-attachment → Stage.Realization D
  first-coordinate = fst ∘ product-backward

  parameter-coordinate : Stage.Realization product-attachment → Y
  parameter-coordinate = snd ∘ product-backward

  first-coordinate-computes : (z : Stage.Realization D) (y : Y)
    → first-coordinate (product-forward (z , y)) ≡ z
  first-coordinate-computes z y = cong fst (product-retraction (z , y))

  parameter-coordinate-computes : (z : Stage.Realization D) (y : Y)
    → parameter-coordinate (product-forward (z , y)) ≡ y
  parameter-coordinate-computes z y = cong snd (product-retraction (z , y))

  product-matching-computes : (c : Cell) (b : Boundary c) (y : Y)
    → cong (λ z → product-forward (z , y)) (push (c , b))
      ≡ push ((c , y) , b)
  product-matching-computes c b y = refl
