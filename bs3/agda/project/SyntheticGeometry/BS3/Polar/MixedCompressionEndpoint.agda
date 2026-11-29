{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.MixedCompressionEndpoint where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as D
import SyntheticGeometry.BS3.Polar.MixedCompression as C

module Construction (A Side : Type) (L : A → Type) (k : (j : A) → L j → Side)
  (axis-dec : Discrete A) (corner-dec : Discrete (D.Model.Corner A Side L k))
  (normal : D.Model.Corner A Side L k) where
  module Model = D.Model A Side L k using (Corner)
  module Compression = C.Construction A Side L k axis-dec corner-dec normal
    using (corner-color)
  abstract
    other-at-axis : (c : Model.Corner) → c .fst .fst ≡ normal .fst .fst
      → ¬ (c ≡ normal) → Compression.corner-color c ≡ inl false
    other-at-axis c@((m , u) , mixed) same apart with axis-dec m (normal .fst .fst)
    ... | no n = Empty.rec (n same)
    ... | yes p with corner-dec c normal
    ...   | yes q = Empty.rec (apart q)
    ...   | no n = refl
