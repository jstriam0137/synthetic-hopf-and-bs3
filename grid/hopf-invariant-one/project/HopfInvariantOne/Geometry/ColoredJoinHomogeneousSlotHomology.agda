{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinHomogeneousSlotHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.FiniteCochainCoordinates as Coordinates
import HopfInvariantOne.Geometry.ColoredJoinWeightedSlots as Geo

module At (B : Type₀) (b₀ : B) (A : Type₀) (weight : A → ℕ) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m s t : ℕ) where
  module G = Geo.At B b₀ m t A weight combine V twice using (module Wt; module Window)
  module Top = G.Window s using (module L; module R; module Charts; module Geo)
  module Charts (a : AbGroupEquiv Top.L.M.O.S.S.A (G.Wt.Coeff s)) (b : AbGroupEquiv Top.L.M.O.U.S.A (G.Wt.Coeff (suc s)))
    (c : AbGroupEquiv Top.R.M.O.U.S.A (G.Wt.Coeff (suc (suc s)))) where
    module G₀ = Top.Charts a b c using (module P; module Q)
    module Faces (p : G₀.P.Homogeneous) (q : G₀.Q.Homogeneous) where
      module C = Coordinates.At Top.Geo.Source.complex (G.Wt.Rows m s) (G.Wt.Rows m (suc s)) (G.Wt.Rows m (suc (suc s)))
        G₀.P.coordinates G₀.Q.coordinates G₀.Q.upper Top.L.matrix Top.R.matrix (G₀.P.FromHomogeneous.reads p) (G₀.Q.FromHomogeneous.reads q)
        using (complex; equivalence; module After)
      open C public
