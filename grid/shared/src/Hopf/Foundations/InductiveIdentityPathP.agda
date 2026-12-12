{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentityPathP where

-- Ordinary inductive endpoint casts for a relevant dependent cubical
-- path. Constructor certificates leave the complete path unchanged.
open import Cubical.Foundations.Prelude
import Hopf.Foundations.InductiveIdentity as Id

cast : ∀ {ℓ} {A : I → Type ℓ}
  {a a' : A i0} {b b' : A i1} →
  Id.Identity a a' → Id.Identity b b' →
  PathP A a b → PathP A a' b'
cast Id.identity Id.identity path = path
