{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.WallChartBoundaries17 where

-- A reduction boundary around the complete checked wall-chart operator.
-- Its exact map and full constant path are retained in the readback
-- equality.  Keeping this in a separate module also protects it from
-- unfolding inside later abstract proof blocks.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; length)
open import Hopf.Geometry.WallSuspensionModel using (NormalizedChart; WallSphere; chart; onConstants; normalizedChart)
import Hopf.Geometry.WallSections17 as Sections

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module S = Sections.Construction Cell proper inclusive weaken reflexive rank
  module W = S.W
  module C = S.C

  module Coefficients (X : Type ℓ) (ambient : W.Region) (P : Type ℓ)
    (rho : P → C.Cochain17 (W.holds ambient) X) where

    module T = S.Target X
    module Original = T.Coefficients ambient P rho

    abstract
      model : (fs : List W.FacetPair) (b : W.Region) (j : W.Inclusion b ambient)
        → W.AllClips Original.CoefficientRoom fs b
        → NormalizedChart (WallSphere (length fs)) P (T.Sec (W.walls fs b))
          (Original.wallReference fs b j)
      model = Original.wallModel

      modelReadback : (fs : List W.FacetPair) (b : W.Region)
        (j : W.Inclusion b ambient) (ready : W.AllClips Original.CoefficientRoom fs b)
        → model fs b j ready ≡ Original.wallModel fs b j ready
      modelReadback fs b j ready i = normalizedChart
        (equivEq {e = chart (model fs b j ready)}
          {f = chart (Original.wallModel fs b j ready)} refl i)
        (onConstants (Original.wallModel fs b j ready))
