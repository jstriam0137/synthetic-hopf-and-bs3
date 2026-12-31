{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSpheres where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn using (S₊)
open import RimTriangle using (Power)

-- The low stable sphere groups needed in the relative calculation.
record Bounds : Type₀ where
  field
    one   : Power 2 (S₊ 31)
    two   : Power 2 (S₊ 30)
    four  : Power 1 (S₊ 28)
    five  : Power 1 (S₊ 27)
    six   : Power 2 (S₊ 26)
    eight : Power 2 (S₊ 24)
    nine  : Power 2 (S₊ 23)
