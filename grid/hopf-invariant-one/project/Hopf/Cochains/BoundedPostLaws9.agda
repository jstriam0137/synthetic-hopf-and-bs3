{-# OPTIONS --safe --cubical #-}

-- Coefficient laws at the target/axis observation height.  The actual
-- postcomposition functions are those in BoundedPost10; these lemmas
-- do not add a second section representation or a higher-rank post map.
module Hopf.Cochains.BoundedPostLaws9 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where

  module C = Core.Construction Cell proper inclusive weaken rank
  module P = Post.Construction Cell proper inclusive weaken rank

  abstract
    postConstant9 : {X Y : Type ℓ} (U : C.Region) (f : X → Y) (x : X) →
      P.post9 U f (C.const9 U x) ≡ C.const9 U (f x)
    postConstant9 U f x = refl

    postIdentity9 : {X : Type ℓ} (U : C.Region) (s : C.Cochain9 U X) →
      P.post9 U (idfun X) s ≡ s
    postIdentity9 U s = refl

    postComposition9 : {X Y Z : Type ℓ} (U : C.Region)
      (f : X → Y) (g : Y → Z) (s : C.Cochain9 U X) →
      P.post9 U g (P.post9 U f s) ≡ P.post9 U (g ∘ f) s
    postComposition9 U f g s = refl

    postRestriction9 : {X Y : Type ℓ} {U V : C.Region}
      (j : (p : Cell) → U p → V p) (f : X → Y) (s : C.Cochain9 V X) →
      C.res9 j (P.post9 V f s) ≡ P.post9 U f (C.res9 j s)
    postRestriction9 = P.post-restrict9
