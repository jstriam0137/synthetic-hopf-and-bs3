{-# OPTIONS --safe --cubical #-}

-- Coefficient laws at the target/axis observation height.  The actual
-- postcomposition functions are those in BoundedPost10; these lemmas
-- do not add a second section representation or a higher-rank post map.
module Hopf.Cochains.BoundedPostLaws9 where

open import Cubical.Foundations.Prelude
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
    postConstant9 U f x _ = C.const9 U (f x)

  open P public using () renaming (post-restrict9 to postRestriction9)
