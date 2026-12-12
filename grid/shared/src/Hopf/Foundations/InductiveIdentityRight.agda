{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentityRight where

open import Cubical.Foundations.Prelude
import Hopf.Foundations.InductiveIdentity as Id

-- A constructor certificate unfolds at a fresh interval variable to its
-- RIGHT endpoint. The path boundary remains the original left and right.
-- No Path-to-Identity conversion or new computational equality is assumed.
rightPath : {ℓ : Level} {A : Type ℓ} {x y : A} → Id.Identity x y → x ≡ y
rightPath {x = x} {y = y} q = sym (Id.identityToPath {x = y} {y = x} (Id.reverse q))
