{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.Stage17DropPostLaws9 where

-- Ordinary truncation of complete cochain towers, with the full
-- constant and restriction paths retained before coefficient maps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.BoundedPostLaws9 as Laws

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; Cochain9; const17; const9; res17; res9;
      lower10; lower11; lower12; lower13; lower14; lower15; lower16; lower17)
  module P = Post.Construction Cell proper inclusive weaken rank using (post9)
  module L = Laws.Construction Cell proper inclusive weaken rank
    using (postConstant9; postRestriction9)

  drop9 : {U : Cell → Type ℓ} {X : Type ℓ} → C.Cochain17 U X → C.Cochain9 U X
  drop9 s = C.lower10 (C.lower11 (C.lower12 (C.lower13
    (C.lower14 (C.lower15 (C.lower16 (C.lower17 s)))))))

  after : {X Y : Type ℓ} (U : Cell → Type ℓ) → (X → Y) →
    C.Cochain17 U X → C.Cochain9 U Y
  after U h s = P.post9 U h (drop9 s)

  abstract
    dropConstant : {X : Type ℓ} (U : Cell → Type ℓ) (x : X) →
      drop9 (C.const17 U x) ≡ C.const9 U x
    dropConstant U x = refl

    dropRestriction : {X : Type ℓ} {U V : Cell → Type ℓ}
      (j : (p : Cell) → U p → V p) (s : C.Cochain17 V X) →
      drop9 (C.res17 j s) ≡ C.res9 j (drop9 s)
    dropRestriction j s = refl

    postDropConstant : {X Y : Type ℓ} (U : Cell → Type ℓ) (h : X → Y) (x : X) →
      after U h (C.const17 U x) ≡ C.const9 U (h x)
    postDropConstant U h x i = L.postConstant9 U h x i

    postDropRestriction : {X Y : Type ℓ} {U V : Cell → Type ℓ}
      (j : (p : Cell) → U p → V p) (h : X → Y) (s : C.Cochain17 V X) →
      C.res9 j (after V h s) ≡ after U h (C.res17 j s)
    postDropRestriction j h s i = L.postRestriction9 j h (drop9 s) i
