{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePolynomialFactors where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
import Cubical.Data.FinData.Base as F
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as W
import HopfInvariantOne.Geometry.EMAdmissibleLetterPolynomial as Letters
import HopfInvariantOne.Serre.AdmissibleFiberFlatMonomial as Flat

module At (k D : ℕ) where
  module H = W.At k D using (module Fd; module C; letter; letters)
  module L = Letters.At H.Fd.n using (leaf; module Fm)
  module A = Flat.At k D using (factor; actual; product)
  abstract
    factor : (i : F.Fin H.Fd.count) → L.leaf (H.letter i) ≡ A.factor i
    factor i = refl
    factors : (i : F.Fin H.Fd.count) → L.leaf (V.lookup i H.letters) ≡ A.factor i
    factors i = cong L.leaf (funExt⁻ (VP.FinVec→Vec→FinVec H.letter) i) ∙ factor i
