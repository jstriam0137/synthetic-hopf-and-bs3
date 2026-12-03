{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectedRelativeProductArms where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose-path)
import HopfInvariantOne.Serre.RelativeOneSidedArms as Mixed
import HopfInvariantOne.Serre.MixedHomotopyNaturality as Eval
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Smash
import HopfInvariantOne.Geometry.FiberNullDifference as Change

-- Reduce the two *shortened* long-interval arms to genuine smash
-- pairings with the corresponding absolute projection of the input.
module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) where
  module U = Mixed.Construction X Y f g using (F; G; module N; module L; module R; module Mapped)
  module Along {D E : Pointed₀} (liftCorner : fiber∙ U.N.k →∙ D) (short : D →∙ E) (hom : isHomogeneous E) where
    private
      h = short ∘∙ liftCorner
      module P = U.Mapped E h hom using (plain-left; plain-right; left-factor; right-factor)
    left = liftCorner ∘∙ P.plain-left
    right = liftCorner ∘∙ P.plain-right
    left-mixed = h ∘∙ U.L.product
    right-mixed = h ∘∙ U.R.product
    module On (p q : ℕ) (x : πAb p U.F .fst) (y : πAb q U.G .fst) where
      private module S = Smash.Universal U.F U.G p q using (degree; universal)
      n = S.degree
      t = S.universal x y
      private module V = Eval.Construction U.F U.G E p q x y using (left; right)
      x₀ : πAb p X .fst
      x₀ = πAbMap p (fst , refl) .fst x
      y₀ : πAb q Y .fst
      y₀ = πAbMap q (fst , refl) .fst y
      abstract
        left-evaluation : πAbMap n short .fst (πAbMap n left .fst t) ≡ Smash.Smash.pairing p q left-mixed x₀ y
        left-evaluation = map-compose-path n short left (h ∘∙ P.plain-left) (sym (∘∙-assoc short liftCorner P.plain-left)) t
          ∙ V.left {C = typ X} fst (h ∘∙ P.plain-left) left-mixed P.left-factor
        right-evaluation : πAbMap n short .fst (πAbMap n right .fst t) ≡ Smash.Smash.pairing p q right-mixed x y₀
        right-evaluation = map-compose-path n short right (h ∘∙ P.plain-right) (sym (∘∙-assoc short liftCorner P.plain-right)) t
          ∙ V.right {D = typ Y} fst (h ∘∙ P.plain-right) right-mixed P.right-factor
