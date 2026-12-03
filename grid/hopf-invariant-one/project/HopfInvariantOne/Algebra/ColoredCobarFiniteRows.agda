{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarFiniteRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-sucℕ; ≤-trans; <-irrefl)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
import Cubical.Data.Maybe.Base as Maybe
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (unused; unused-unique)
import HopfInvariantOne.Algebra.ColoredCobarWordCoordinates as Coordinates
import HopfInvariantOne.Algebra.ColoredCobarGradedBlocks as Gr

-- The unrestricted color-row formula can represent every cochain on
-- the specified finite colors. Parsing rejects repeated, out-of-order,
-- and out-of-range colors. On every decorated block cell it is a retraction.
module At (A : Type₀) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module G = Gr.At A V twice
  open Coordinates.At A using (BlockWord)
  open AbGroupStr (V .snd) using (0g)
  private
    omitted : ∀ {m} → BlockWord m → BlockWord (suc m)
    omitted (r , t , as) = r , skip t , as
    unmarked : ∀ {m} → BlockWord m → BlockWord (suc m)
    unmarked (r , t , as) = r , more t , as
    marked : ∀ {m} → A → BlockWord m → BlockWord (suc m)
    marked a (r , t , as) = suc r , end t , a Vec.∷ as
    selected : ∀ m → (G.Colored → Maybe (BlockWord m)) → G.R.Row → Maybe (BlockWord (suc m))
    selected m run [] = just (zero , end (unused m) , Vec.[])
    selected m run ((unit , d) ∷ xs) = map-Maybe unmarked (run (d , xs))
    selected m run ((pos a , d) ∷ xs) = map-Maybe (marked a) (run (d , xs))

  parse : (m j : ℕ) → G.Colored → Maybe (BlockWord m)
  parse zero j z = nothing
  parse (suc m) j z with discreteℕ j (z .fst)
  ... | yes _ = selected m (parse m (suc j)) (z .snd)
  ... | no _ = map-Maybe omitted (parse m (suc j) z)

  private
    low : ∀ {m r} j (as : Vec.Vec A r) (x : Cell m (suc r)) → j ≤ G.raw j as x .fst
    low j as (skip x) = ≤-trans ≤-sucℕ (low (suc j) as x)
    low j Vec.[] (end x) = ≤-refl
    low j (a Vec.∷ as) (end x) = ≤-refl
    low j as (more x) = ≤-refl
    use-it : ∀ m j (z : G.Colored) → j ≡ z .fst → parse (suc m) j z ≡ selected m (parse m (suc j)) (z .snd)
    use-it m j z eq with discreteℕ j (z .fst)
    ... | yes p = refl
    ... | no neq = rec (neq eq)
    skip-it : ∀ m j (z : G.Colored) → (j ≡ z .fst → ⊥) → parse (suc m) j z ≡ map-Maybe omitted (parse m (suc j) z)
    skip-it m j z neq with discreteℕ j (z .fst)
    ... | yes p = rec (neq p)
    ... | no n = refl

  parse-raw : ∀ {m r} j (as : Vec.Vec A r) (x : Cell m (suc r)) → parse m j (G.raw j as x) ≡ just (r , x , as)
  parse-raw j as (skip {m} x) = skip-it m j (G.raw (suc j) as x)
    (λ p → <-irrefl (subst (suc j ≤_) (sym p) (low (suc j) as x))) ∙ cong (map-Maybe omitted) (parse-raw (suc j) as x)
  parse-raw j Vec.[] (end {m} x) = use-it m j (j , []) refl ∙ cong (λ t → just (zero , end t , Vec.[])) (unused-unique x)
  parse-raw j (a Vec.∷ as) (end {m} x) = use-it m j (G.prepend j (pos a) (G.raw (suc j) as x)) refl
    ∙ cong (map-Maybe (marked a)) (parse-raw (suc j) as x)
  parse-raw j as (more {m} x) = use-it m j (G.prepend j unit (G.raw (suc j) as x)) refl
    ∙ cong (map-Maybe unmarked) (parse-raw (suc j) as x)

  extension : ∀ m j → (BlockWord m → V .fst) → G.R.C
  extension m j f c xs = Maybe.rec 0g f (parse m j (c , xs))
  restrict-extension : ∀ {m r} j (f : BlockWord m → V .fst) (as : Vec.Vec A r) (x : Cell m (suc r))
    → G.pull (extension m j f) j as x ≡ f (r , x , as)
  restrict-extension j f as x = cong (Maybe.rec 0g f) (parse-raw j as x)
