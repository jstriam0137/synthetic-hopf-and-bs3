{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenThroughThirteen where

-- Identify the fifteenth diagonal on S¹³ with its stable value by suspension.

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import FifteenUpperKernel using (B₁₃; B₁₄; E₁₃)
open import FifteenUpperClosed using (thirteen; through)
open import ThirteenNuDeath public using (vanishes; column; injective)

suspension : GroupEquiv B₁₃ B₁₄
suspension = BijectionIsoToGroupEquiv (bijIso E₁₃ injective thirteen)

stable : GroupEquiv B₁₃ (Stem.G 15 0)
stable = compGroupEquiv suspension through
