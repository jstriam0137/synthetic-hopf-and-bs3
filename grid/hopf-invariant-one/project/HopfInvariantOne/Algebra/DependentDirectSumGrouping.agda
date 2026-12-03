{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.DependentDirectSumGrouping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as DS

module At (I : Type₀) (J : I → Type₀) (A : (i : I) → J i → AbGroup ℓ-zero) where
  module Flat = DS.Construction (Σ I J) (λ z → A (z .fst) (z .snd))
  module Fiber (i : I) = DS.Construction (J i) (A i)
  module Nested = DS.Construction I (λ i → Fiber.Total i)
  group : AbGroupHom Flat.Total Nested.Total
  group = UP.⊕HIT→H-hom _ Flat.Carrier Flat.structure Nested.Total
    (λ { (i , j) → compGroupHom (Fiber.basis i j) (Nested.basis i) })
  row : (i : I) → AbGroupHom (Fiber.Total i) Flat.Total
  row i = UP.⊕HIT→H-hom (J i) (Fiber.Carrier i) (Fiber.structure i) Flat.Total (λ j → Flat.basis (i , j))
  ungroup : AbGroupHom Nested.Total Flat.Total
  ungroup = UP.⊕HIT→H-hom I Nested.Carrier Nested.structure Flat.Total row
  private
    ret : ∀ x → ungroup .fst (group .fst x) ≡ x
    ret = Flat.hom-agreement Flat.Total (compGroupHom group ungroup) idGroupHom (λ _ _ → refl)
    sec : ∀ x → group .fst (ungroup .fst x) ≡ x
    sec = Nested.hom-agreement Nested.Total (compGroupHom ungroup group) idGroupHom
      (λ i → Fiber.hom-agreement i Nested.Total (compGroupHom (row i) group) (Nested.basis i) (λ _ _ → refl))
  equivalence : AbGroupEquiv Flat.Total Nested.Total
  equivalence = isoToEquiv (iso (group .fst) (ungroup .fst) sec ret) , group .snd
