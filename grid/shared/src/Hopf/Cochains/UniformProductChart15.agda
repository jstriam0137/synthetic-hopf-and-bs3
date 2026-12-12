{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.UniformProductChart15 where

-- The four actual radius-64 grid instances share the same checked wall
-- proofs.  Case analysis only identifies the coordinate and sphere
-- dimensions; no cochain transport or further mathematical input is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (_×_)
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoundary using (Boundary)
open import Hopf.Cochains.SuspensionDescent using (constantFunction)
import Hopf.Geometry.GridMultiplicationData as Geometry
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Geometry.ProductSphereChart15 as ProductCharts

module Sections (a : AlgebraCase) where
  module G = Geometry.Construction a using
    (AmbientInput; AmbientProper; AmbientFace; ambient-weaken; ambient-rank; ValidInput)
  module Source = Core.Construction G.AmbientInput G.AmbientProper G.AmbientFace
    G.ambient-weaken G.ambient-rank using (Cochain15; const15)

  SourceSection : Type₀ → Type₀
  SourceSection X = Source.Cochain15 G.ValidInput X

  sourceConstant : {X : Type₀} → X → SourceSection X
  sourceConstant = Source.const15 G.ValidInput

pairChart : (a : AlgebraCase) (X : Type₀)
  → (Sphere a × Sphere a → X) ≃ Sections.SourceSection a X
pairChart real X = ProductCharts.Construction.Target.productChart15 128 0 0 (127 , refl)
  (14 , refl) (14 , refl) X
pairChart complex X = ProductCharts.Construction.Target.productChart15 128 1 1 (127 , refl)
  (12 , refl) (12 , refl) X
pairChart quaternionic X = ProductCharts.Construction.Target.productChart15 128 3 3 (127 , refl)
  (8 , refl) (8 , refl) X
pairChart octonionic X = ProductCharts.Construction.Target.productChart15 128 7 7 (127 , refl)
  (0 , refl) (0 , refl) X

