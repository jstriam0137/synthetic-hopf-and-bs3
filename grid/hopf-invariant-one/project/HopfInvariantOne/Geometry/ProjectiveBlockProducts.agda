{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; _and_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData as F
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

Blocks : Type₀ → ℕ → Type₀
Blocks Y zero = Unit
Blocks Y (suc b) = Blocks Y b × Y
axis : (Y : Type₀) {b : ℕ} → F.Fin b → Blocks Y b → Y
axis Y F.zero = snd
axis Y (F.suc i) = λ x → axis Y i (x .fst)
allFinite : (b : ℕ) → (F.Fin b → Bool) → Bool
allFinite zero v = true
allFinite (suc b) v = v F.zero and allFinite b (λ i → v (F.suc i))

module At (Y : Type₀) where
  Class = Tag.Tag.Class Y
  external : (b : ℕ) → (F.Fin b → Class) → Tag.Tag.Class (Blocks Y b)
  external zero v = Mon.At.P.one Unit
  external (suc b) v = Mon.At.raw (Blocks Y (suc b))
    (Tag.Tag.pull (Blocks Y (suc b)) fst (external b (λ i → v (F.suc i))))
    (Tag.Tag.pull (Blocks Y (suc b)) snd (v F.zero))
