{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedSquareSpan where

-- A small algebraic interface for the generator argument in geometric
-- resolution realization.  The coverage hypothesis is explicit: this
-- file does not assert Steenrod completeness for an EM space.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT

record SquareGroups : Type₁ where
  field
    groups : ℕ → AbGroup ℓ-zero
    squares : (d i : ℕ) → AbGroupHom (groups d) (groups (d + i))

record SquareMap (M N : SquareGroups) : Type₀ where
  open SquareGroups
  field
    component : (d : ℕ) → AbGroupHom (M .groups d) (N .groups d)
    commutes : (d i : ℕ) (x : M .groups d .fst)
      → component (d + i) .fst (M .squares d i .fst x)
        ≡ N .squares d i .fst (component d .fst x)

open SquareGroups
open SquareMap

shift : SquareGroups → SquareGroups
shift M .groups d = M .groups (suc d)
shift M .squares d i = M .squares (suc d) i

shift-map : {M N : SquareGroups} → SquareMap M N → SquareMap (shift M) (shift N)
shift-map f .component d = f .component (suc d)
shift-map f .commutes d i = f .commutes (suc d) i

compose : {M N P : SquareGroups} → SquareMap M N → SquareMap N P → SquareMap M P
compose f g .component d = compGroupHom (f .component d) (g .component d)
compose f g .commutes d i x =
  cong (g .component (d + i) .fst) (f .commutes d i x)
  ∙ g .commutes d i (f .component d .fst x)

module Expressions (J : Type₀) (degree : J → ℕ) where
  data Term : ℕ → Type₀ where
    zero-term : {d : ℕ} → Term d
    generator : (j : J) → Term (degree j)
    sum : {d : ℕ} → Term d → Term d → Term d
    square : {d : ℕ} (i : ℕ) → Term d → Term (d + i)

  Generators : SquareGroups → Type₀
  Generators M = (j : J) → M .groups (degree j) .fst

  evaluate : (M : SquareGroups) → Generators M → {d : ℕ} → Term d → M .groups d .fst
  evaluate M g {d} zero-term = AbGroupStr.0g (M .groups d .snd)
  evaluate M g (generator j) = g j
  evaluate M g {d} (sum x y) = AbGroupStr._+_ (M .groups d .snd) (evaluate M g x) (evaluate M g y)
  evaluate M g (square {d} i x) = M .squares d i .fst (evaluate M g x)

  Covers : (M : SquareGroups) → Generators M → Type₀
  Covers M g = (d : ℕ) (x : M .groups d .fst)
    → PT.∥ Σ[ t ∈ Term d ] evaluate M g t ≡ x ∥₁

  map-evaluation : {M N : SquareGroups} (f : SquareMap M N) (g : Generators M)
    {d : ℕ} (t : Term d)
    → f .component d .fst (evaluate M g t)
      ≡ evaluate N (λ j → f .component (degree j) .fst (g j)) t
  map-evaluation f g zero-term = IsGroupHom.pres1 (f .component _ .snd)
  map-evaluation f g (generator j) = refl
  map-evaluation {N = N} f g {d} (sum x y) =
    IsGroupHom.pres· (f .component d .snd) _ _
    ∙ cong₂ (AbGroupStr._+_ (N .groups d .snd)) (map-evaluation f g x) (map-evaluation f g y)
  map-evaluation {N = N} f g (square {d} i x) =
    f .commutes d i (evaluate _ g x)
    ∙ cong (N .squares d i .fst) (map-evaluation f g x)

  generators-evaluation : (M : SquareGroups) (g h : Generators M)
    → ((j : J) → g j ≡ h j) → {d : ℕ} (t : Term d)
    → evaluate M g t ≡ evaluate M h t
  generators-evaluation M g h equal t =
    cong (λ v → evaluate M v t) (funExt equal)

  determined-by-generators : {M N : SquareGroups} (g : Generators M)
    → Covers M g → (f h : SquareMap M N)
    → ((j : J) → f .component (degree j) .fst (g j) ≡ h .component (degree j) .fst (g j))
    → (d : ℕ) → f .component d ≡ h .component d
  determined-by-generators {N = N} g cover f h agrees d = GroupHom≡
    (funExt λ x → PT.rec (AbGroupStr.is-set (N .groups d .snd) _ _)
      (λ { (t , equal) → sym (cong (f .component d .fst) equal)
        ∙ map-evaluation f g t
        ∙ generators-evaluation N _ _ agrees t
        ∙ sym (map-evaluation h g t)
        ∙ cong (h .component d .fst) equal })
      (cover d x))
