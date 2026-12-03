{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarBoundedSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.ColoredCobarFiniteCone as Cone
import HopfInvariantOne.Algebra.FiniteFilteredSquareElimination as Elimination

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module K = Cone.At A combine V twice m
  open K using (module F; module C; module R)
  module E = Elimination.At C.Column C.differential (R.coupling m) C.column-twice
  private
    local-fillers : ∀ r n → Cone.Window m r n → F.Active r n
    local-fillers r zero tt = tt
    local-fillers r (suc n) (p , ps) = C.Feasible.primitive-column r p , local-fillers (suc r) n ps
  FiniteSquare = E.SquareZero zero m
  acyclic : FiniteSquare → (z : F.Row zero m) → E.T zero m z ≡ F.zeros zero m
    → Σ[ y ∈ F.Row zero m ] E.T zero m y ≡ z
  acyclic = E.solve zero m (local-fillers zero m (Cone.full-window m))
