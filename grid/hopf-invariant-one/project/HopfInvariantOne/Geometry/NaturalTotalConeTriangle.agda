{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.NaturalTotalConeTriangle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (symIso)

-- d and t are paths with the same source.  The path w in the singleton
-- records their third edge and its entire square.  Rotating a filling is
-- natural for every target function, including functions between higher types.
module At {ℓ : Level} (X : Type ℓ) (x : X) where
  S = singl x
  module Cells (d t : S) (w : d ≡ t) where
    Side : {Z : Type ℓ} (n : X → Z) → n x ≡ n (d .fst) → Type ℓ
    Side n l = PathP (λ i → n x ≡ n (w i .fst)) l (cong n (t .snd))
    Front : {Z : Type ℓ} (n : X → Z) → n x ≡ n (d .fst) → Type ℓ
    Front n l = PathP (λ i → n x ≡ n (d .snd i)) refl l

    record Rotation : Type (ℓ-suc ℓ) where
      field
        iso : {Z : Type ℓ} (n : X → Z) (l : n x ≡ n (d .fst)) → Iso (Side n l) (Front n l)
        natural : {Z W : Type ℓ} (h : Z → W) (n : X → Z) (l : n x ≡ n (d .fst)) (k : Side n l) →
          Iso.fun (iso (λ z → h (n z)) (cong h l)) (λ i j → h (k i j))
            ≡ (λ i j → h (Iso.fun (iso n l) k i j))

  rotation : (d t : S) (w : d ≡ t) → Cells.Rotation d t w
  rotation d t w = J (λ t w → Cells.Rotation d t w) (at-refl d) w
    where
    point : Cells.Rotation (x , refl) (x , refl) refl
    Cells.Rotation.iso point n l = symIso
    Cells.Rotation.natural point h n l k = refl
    at-refl : (d : S) → Cells.Rotation d d refl
    at-refl (y , p) = J (λ y p → Cells.Rotation (y , p) (y , p) refl) point p
