{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Verification where

-- The projection names in the summary come from the same record as
-- the uniform classification. The separate entry in stem 21 is π₂₃(S²).
open import VerifyGeometry public using (geometry)
open import SphereClassification using (module Diagonals)
open import VerifyClassification public
  using (diagonals; classify; certificate; sphereEquiv; stableEquiv; twenty-at-one; tt)
  renaming (stable to classify-stable)
open Diagonals diagonals public
open import VerifyTwentyOne public using () renaming (diagonal to twenty-one)
