{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarSplitDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; skip; end; more)
import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap as Raw
import HopfInvariantOne.Algebra.ColoredCobarGradedBlocks as Gr
import HopfInvariantOne.Algebra.ColoredCobarReducedCoupling as Cp
import HopfInvariantOne.Algebra.ColoredCobarGradedComparison as Graded

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR; +Comm; +Assoc)
  module D = Raw.At A ℕ combine V twice
  module G = Gr.At A V twice
  module U = G.R
  module Q = Cp.At A combine V twice
  module B = G.B
  prefix : D.C → ℕ → Slot A → D.C
  prefix f c a d xs = f c ((a , d) ∷ xs)
  reduced : Slot A → Slot A → (Slot A → V .fst) → V .fst
  reduced unit v f = 0g
  reduced (pos a) unit f = 0g
  reduced (pos a) (pos b) f = D.total (λ z → f (pos z)) (combine a b)
  extra : D.C → D.C
  extra f c [] = 0g
  extra f c ((u , d) ∷ []) = 0g
  extra f c ((u , d) ∷ (v , e) ∷ xs) = reduced u v (λ w → f c ((w , e) ∷ xs))
    + extra (prefix f c u) d ((v , e) ∷ xs)

  private
    shuffle : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc _ _ _) ∙ cong (w +_) (+Assoc _ _ _ ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc _ _ _)) ∙ +Assoc _ _ _
    product-split : ∀ u v f → D.product u v f ≡ U.product u v f + reduced u v f
    product-split unit v f = sym (+IdR _)
    product-split (pos a) unit f = sym (+IdR _)
    product-split (pos a) (pos b) f = sym (+IdL _)
    rest-split : ∀ f c u d xs → D.rest f c u d xs ≡ U.rest f c u d xs + extra f c ((u , d) ∷ xs)
    rest-split f c unit d [] = sym (+IdR _)
    rest-split f c (pos a) d [] = sym (+IdR _)
    rest-split f c u d ((v , e) ∷ xs) = cong₂ _+_ (product-split u v _) (rest-split (prefix f c u) d v e xs) ∙ shuffle _ _ _ _
  split : ∀ f c xs → D.δ f c xs ≡ U.δ f c xs + extra f c xs
  split f c [] = sym (+IdR _)
  split f c ((unit , d) ∷ xs) = cong (f d xs +_) (rest-split f c unit d xs) ∙ +Assoc _ _ _
  split f c ((pos a , d) ∷ xs) = cong (0g +_) (rest-split f c (pos a) d xs) ∙ +Assoc _ _ _

  private
    first : D.C → ℕ → Slot A → G.Colored → V .fst
    first f c u (d , []) = 0g
    first f c u (d , (v , e) ∷ xs) = reduced u v (λ w → f c ((w , e) ∷ xs))
    step : ∀ f c u (z : G.Colored) → G.eval (extra f) (G.prepend c u z) ≡ first f c u z + G.eval (extra (prefix f c u)) z
    step f c u (d , []) = sym (+IdR 0g)
    step f c u (d , (v , e) ∷ xs) = refl
    unit-step : ∀ f c (z : G.Colored) → G.eval (extra f) (G.prepend c unit z) ≡ G.eval (extra (prefix f c unit)) z
    unit-step f c (d , []) = refl
    unit-step f c (d , (v , e) ∷ xs) = +IdL _
    no-positive : ∀ {m} f j (x : Cell m 1) → G.pull (extra f) j Vec.[] x ≡ 0g
    no-positive f j (skip x) = no-positive f (suc j) x
    no-positive f j (end x) = refl
    no-positive f j (more x) = unit-step f j (G.raw (suc j) Vec.[] x) ∙ no-positive (prefix f j unit) (suc j) x
    no-first : ∀ {m} f c a j (x : Cell m 1) → first f c (pos a) (G.raw j Vec.[] x) ≡ 0g
    no-first f c a j (skip x) = no-first f c a (suc j) x
    no-first f c a j (end x) = refl
    no-first f c a j (more x) = refl
    sum-zero : ∀ xs → Q.sum (λ _ → 0g) xs ≡ 0g
    sum-zero [] = refl
    sum-zero (a ∷ xs) = +IdL _ ∙ sum-zero xs
    sum-agrees : ∀ f xs → D.total f xs ≡ Q.sum f xs
    sum-agrees f [] = refl
    sum-agrees f (a ∷ xs) = cong (f a +_) (sum-agrees f xs)
    first-merge : ∀ {m r} f c a j b (as : Vec.Vec A r) (x : Cell m (suc (suc r)))
      → first f c (pos a) (G.raw j (b Vec.∷ as) x) ≡ Q.sum
        (λ z → B.erase (λ t → G.eval f (G.prepend c (pos z) (G.raw j as t))) x) (combine a b)
    first-merge f c a j b as (skip x) = first-merge f c a (suc j) b as x
    first-merge f c a j b as (end x) = sum-agrees (λ z → G.eval f (G.prepend c (pos z) (G.raw (suc j) as x))) (combine a b)
    first-merge f c a j b as (more x) = sym (sum-zero (combine a b))

  -- This computes the increasing part at each marked word. The only
  -- new terms relative to the block boundary remove an interior
  -- singleton block and merge its incident positive slots.
  extra-coordinate : ∀ {m r} f j (as : Vec.Vec A (suc r)) (x : Cell m (suc (suc r)))
    → G.pull (extra f) j as x ≡ Q.c-step (λ ts → G.pull f j ts) as x
  extra-coordinate f j as (skip x) = extra-coordinate f (suc j) as x
  extra-coordinate f j as (more x) = unit-step f j (G.raw (suc j) as x) ∙ extra-coordinate (prefix f j unit) (suc j) as x
  extra-coordinate f j (a Vec.∷ Vec.[]) (end x) = step f j (pos a) (G.raw (suc j) Vec.[] x)
    ∙ cong₂ _+_ (no-first f j a (suc j) x) (no-positive (prefix f j (pos a)) (suc j) x) ∙ +IdL 0g
  extra-coordinate f j (a Vec.∷ b Vec.∷ as) (end x) = step f j (pos a) (G.raw (suc j) (b Vec.∷ as) x)
    ∙ cong₂ _+_ (first-merge f j a (suc j) b as x) (extra-coordinate (prefix f j (pos a)) (suc j) (b Vec.∷ as) x)

  full-coordinate : ∀ {m r} f j (as : Vec.Vec A (suc r)) (x : Cell m (suc (suc r)))
    → G.pull (D.δ f) j as x ≡ B.δ (G.pull f j as) x + Q.c-step (λ ts → G.pull f j ts) as x
  full-coordinate f j as x = split f (G.raw j as x .fst) (G.raw j as x .snd)
    ∙ cong₂ _+_ (sym (G.boundary f j as x)) (extra-coordinate f j as x)
  zero-coordinate : ∀ {m} f j (x : Cell m 1) → G.pull (D.δ f) j Vec.[] x ≡ B.δ (G.pull f j Vec.[]) x
  zero-coordinate f j x = split f (G.raw j Vec.[] x .fst) (G.raw j Vec.[] x .snd)
    ∙ cong₂ _+_ (sym (G.boundary f j Vec.[] x)) (no-positive f j x) ∙ +IdR _


  module Chart = Graded.At A combine V twice
  normalized-coordinate : ∀ {r} (f : D.N) (as : Vec.Vec A (suc r))
    → D.∂ f (Chart.word as) ≡ Q.n-step (λ ts → f (Chart.word ts)) as
  normalized-coordinate f (a Vec.∷ Vec.[]) = refl
  normalized-coordinate f (a Vec.∷ b Vec.∷ as) = cong₂ _+_ (sum-agrees (λ z → f (z ∷ Chart.word as)) (combine a b))
    (normalized-coordinate (λ t → f (a ∷ t)) (b Vec.∷ as))
