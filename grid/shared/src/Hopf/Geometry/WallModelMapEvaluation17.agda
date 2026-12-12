{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Geometry.WallModelMapEvaluation17 where

-- Project the already checked full normalized-chart readback before
-- substituting product mapping-space coefficients into its record type.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; length)
open import Hopf.Geometry.WallSuspensionModel using (NormalizedChart; WallSphere; chart)
import Hopf.Geometry.WallSections17 as Sections
import Hopf.Geometry.WallChartBoundaries17 as Boundaries

abstract
  readMap : {ℓZ ℓP ℓA : Level}
    (Z : Type ℓZ) (P : Type ℓP) (A : Type ℓA) (reference : P → A)
    (old new : NormalizedChart Z P A reference) → old ≡ new →
    (g : Z → P) → equivFun (chart old) g ≡ equivFun (chart new) g
  readMap Z P A reference old new same g =
    cong (λ model → equivFun (chart model) g) same

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p) (rank : Cell → ℕ) where
  module S = Sections.Construction Cell proper inclusive weaken reflexive rank
    using (module C; module W; module Target)
  module C = S.C using (Cochain17)
  module W = S.W
  module Boundary = Boundaries.Construction Cell proper inclusive weaken reflexive rank
    using (module Coefficients)

  module Coefficients (X : Type ℓ) (ambient : W.Region) (P : Type ℓ)
    (rho : P → C.Cochain17 (W.holds ambient) X) where
    module O = S.Target.Coefficients X ambient P rho
      using (CoefficientRoom; wallReference; wallModel)
    module B = Boundary.Coefficients X ambient P rho using (model; modelReadback)

    abstract
      mapReadback : (fs : List W.FacetPair) (b : W.Region) (j : W.Inclusion b ambient)
        (ready : W.AllClips O.CoefficientRoom fs b) (g : WallSphere (length fs) → P) →
        equivFun (chart (B.model fs b j ready)) g ≡
          equivFun (chart (O.wallModel fs b j ready)) g
      mapReadback fs b j ready g = readMap
        (WallSphere (length fs)) P (C.Cochain17 (W.holds (W.walls fs b)) X)
        (O.wallReference fs b j) (B.model fs b j ready) (O.wallModel fs b j ready)
        (B.modelReadback fs b j ready) g
