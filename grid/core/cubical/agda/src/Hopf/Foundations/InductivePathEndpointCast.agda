{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductivePathEndpointCast where

-- Ordinary fibrant identity certificates cast the entire dependent path.
-- Constructor certificates erase to the original path, including all
-- normalization and higher faces. No strict equality or reflection is used.
open import Cubical.Foundations.Prelude
import Hopf.Foundations.InductiveIdentity as Id

cast : {ℓ : Level} {A : I → Type ℓ}
  {a b : A i0} {c d : A i1} →
  Id.Identity a b → Id.Identity c d → PathP A a c → PathP A b d
cast Id.identity Id.identity path = path
