{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarFiniteCone where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-suc; +-zero)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (Fits; none; next)
import HopfInvariantOne.Algebra.ColoredCobarConeColumns as Columns
import HopfInvariantOne.Algebra.ColoredCobarReducedCoupling as Coupling
import HopfInvariantOne.Algebra.FiniteFilteredCochainElimination as Finite
import HopfInvariantOne.Algebra.FilteredCochainSquareComponents as Components

private
  widen : ∀ {m k} → Fits m k → Fits (suc m) k
  widen none = none
  widen (next p) = next (widen p)
  fits-extra : ∀ n r → Fits (n + r) r
  fits-extra zero zero = none
  fits-extra zero (suc r) = next (fits-extra zero r)
  fits-extra (suc n) r = widen (fits-extra n r)

-- The nonempty widths are exactly counts 0,...,M-1. The local
-- construction never asks for a block vertex outside these colors.
Window : ℕ → ℕ → ℕ → Type₀
Window m r zero = Unit
Window m r (suc n) = Fits m (suc r) × Window m (suc r) n
private
  window : ∀ n r → Window (n + r) r n
  window zero r = tt
  window (suc n) r = next (fits-extra n r) , subst (λ m → Window m (suc r) n) (+-suc n r) (window n (suc r))
full-window : ∀ m → Window m zero m
full-window m = subst (λ k → Window k zero m) (+-zero m) (window m zero)

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd))
  (m : ℕ) where
  module C = Columns.At A V twice m
  module R = Coupling.At A combine V twice
  module F = Finite.At C.Column C.differential (R.coupling m)
  private
    active : ∀ r n → Window m r n → F.Active r n
    active r zero tt = tt
    active r (suc n) (p , ps) = C.Feasible.primitive-column r p , active (suc r) n ps

  -- These are the mixed and twice-increasing components of square-zero
  -- for the concrete cobar. No cohomology comparison is an input.
  module Differential
    (mixed : ∀ r x → F.D (suc r) (F.B r x) ≡ F.B r (F.D r x))
    (reduced-square : ∀ r x → F.B (suc r) (F.B r x) ≡ AbGroupStr.0g (C.Column (suc (suc r)) .snd)) where
    module S = F.Solve C.column-twice mixed reduced-square
    acyclic : (z : F.Row zero m) → F.total zero m (F.Gp.0g zero) z ≡ F.zeros zero m
      → Σ[ y ∈ F.Row zero m ] F.total zero m (F.Gp.0g zero) y ≡ z
    acyclic = S.fill-cycles zero m (active zero m (full-window m))


  module Slices = Components.At C.Column C.differential (R.coupling m) C.column-twice
  -- It suffices to supply the ordinary square-zero law on concentrated
  -- cochains. The mixed and reduced-coproduct equations are extracted
  -- from its two increasing-count components.
  module FromSquare (square : Slices.SlicesSquareZero) where
    module Parts = Slices.FromSquare square
    open Differential Parts.mixed Parts.reduced-square public using (acyclic)
