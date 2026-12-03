{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarGradedComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology as Coh
import HopfInvariantOne.Algebra.ColoredCobarGradedBlocks as BlockRead
import HopfInvariantOne.Algebra.ColoredCobarPositiveFiltration as Filter

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_)
  module G = BlockRead.At A V twice
  module C = Coh.At V twice
  module F = Filter.At A ℕ combine V twice
  module D = F.D
  module B = G.B

  positive-count : ∀ {m r} j (as : Vec.Vec A r) (x : Cell m (suc r))
    → F.count (G.raw j as x .snd) ≡ r
  positive-count j as (skip x) = positive-count (suc j) as x
  positive-count j Vec.[] (end x) = refl
  positive-count j (a Vec.∷ as) (end x) = cong suc (positive-count (suc j) as x)
  positive-count j as (more x) = positive-count (suc j) as x

  -- The full specified coface map on this associated-graded component
  -- commutes with the concrete block deletion map.
  graded-coordinate : ∀ {m r} (f : D.C) j (as : Vec.Vec A r) (x : Cell m (suc r))
    → (∀ i ys → suc (F.count ys) ≡ r → f i ys ≡ 0g)
    → G.pull (D.δ f) j as x ≡ B.δ (G.pull f j as) x
  graded-coordinate f j as x h = F.graded-boundary f (G.raw j as x .fst) (G.raw j as x .snd)
    (λ i ys p → h i ys (p ∙ positive-count j as x)) ∙ sym (G.boundary f j as x)

  word : ∀ {k} → Vec.Vec A k → List A
  word Vec.[] = []
  word (a Vec.∷ as) = a ∷ word as

  -- Placing one normalized tensor on all cells yields precisely the
  -- constant generator of block cohomology, not an arbitrary unit.
  named-generator : ∀ {m r} (f : D.N) j (as : Vec.Vec A r) (x : Cell m (suc r))
    → G.pull (D.include f) j as x ≡ C.constant (f (word as)) x
  named-generator f j as (skip x) = named-generator f (suc j) as x
  named-generator f j Vec.[] (end x) = no-tail x
    where
    no-tail : ∀ {m} (u : Cell m zero) → f [] ≡ C.constant (f []) u
    no-tail no-colors = refl
    no-tail (skip u) = no-tail u
  named-generator f j (a Vec.∷ as) (end x) = named-generator (λ t → f (a ∷ t)) (suc j) as x
  named-generator f j as (more x) = refl
