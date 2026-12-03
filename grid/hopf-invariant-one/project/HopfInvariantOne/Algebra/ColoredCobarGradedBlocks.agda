{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarGradedBlocks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap as Cobar
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks

module At (A : Type₀) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +Comm; +IdL; +IdR)
  module R = Cobar.At A ℕ (λ _ _ → []) V twice
  module B = Blocks.At V twice
  Colored = ℕ × R.Row

  prepend : ℕ → Slot A → Colored → Colored
  prepend c u z = c , (u , z .fst) ∷ z .snd
  -- Enumerate all selected colors from j upward. The ordered positive
  -- labels decorate the cuts between blocks; the other gaps are units.
  raw : ∀ {m r} → ℕ → Vec.Vec A r → Cell m (suc r) → Colored
  raw j as (skip x) = raw (suc j) as x
  raw j Vec.[] (end x) = j , []
  raw j (a Vec.∷ as) (end x) = prepend j (pos a) (raw (suc j) as x)
  raw j as (more x) = prepend j unit (raw (suc j) as x)
  eval : R.C → Colored → V .fst
  eval f z = f (z .fst) (z .snd)
  pull : ∀ {m r} → R.C → ℕ → Vec.Vec A r → B.C m (suc r)
  pull f j as x = eval f (raw j as x)

  private
    prefix : R.C → ℕ → Slot A → R.C
    prefix f c u d xs = f c ((u , d) ∷ xs)
    singleton-face : R.C → ℕ → Colored → V .fst
    singleton-face f c (d , []) = f c []
    singleton-face f c (d , (unit , e) ∷ xs) = 0g
    singleton-face f c (d , (pos a , e) ∷ xs) = f c ((pos a , e) ∷ xs)

    after : ∀ {m k} → ℕ → ℕ → Vec.Vec A k → Cell m k → Colored
    after c j Vec.[] x = c , []
    after c j (a Vec.∷ as) x = prepend c (pos a) (raw j as x)
    after-skip : ∀ {m k} c j (as : Vec.Vec A k) (x : Cell m k)
      → after c j as (skip x) ≡ after c (suc j) as x
    after-skip c j Vec.[] x = refl
    after-skip c j (a Vec.∷ as) x = refl
    raw-end : ∀ {m k} j (as : Vec.Vec A k) (x : Cell m k)
      → raw j as (end x) ≡ after j (suc j) as x
    raw-end j Vec.[] x = refl
    raw-end j (a Vec.∷ as) x = refl
    erase-computes : ∀ {m r} (f : R.C) c j (as : Vec.Vec A r) (x : Cell m (suc r))
      → B.erase (λ t → eval f (after c j as t)) x ≡ singleton-face f c (raw j as x)
    erase-computes f c j as (skip x) = cong (λ v → B.erase v x)
      (funExt (λ t → cong (eval f) (after-skip c j as t))) ∙ erase-computes f c (suc j) as x
    erase-computes f c j Vec.[] (end x) = refl
    erase-computes f c j (a Vec.∷ as) (end x) = refl
    erase-computes f c j as (more x) = refl

    pos-step : ∀ f c a (z : Colored) → eval (R.δ f) (prepend c (pos a) z) ≡ eval (R.δ (prefix f c (pos a))) z
    pos-step f c a (d , []) = +IdL 0g
    pos-step f c a (d , (unit , e) ∷ ys) = +IdL _
    pos-step f c a (d , (pos b , e) ∷ ys) = +IdL _
    unit-step : ∀ f c (z : Colored) → eval (R.δ f) (prepend c unit z)
      ≡ eval f z + (eval (R.δ (prefix f c unit)) z + singleton-face f c z)
    unit-step f c (d , []) = cong (f d [] +_) (sym (+IdL (f c [])))
    unit-step f c (d , (unit , e) ∷ ys) = cong (f d ((unit , e) ∷ ys) +_) (sym (+IdR _))
    unit-step f c (d , (pos a , e) ∷ ys) = cong (f d ((pos a , e) ∷ ys) +_)
      (+Comm _ _ ∙ cong (_+ f c ((pos a , e) ∷ ys)) (sym (+IdL _)))
    no-block : ∀ {m} (f : B.C m zero) x → B.δ f x ≡ 0g
    no-block f no-colors = refl
    no-block f (skip x) = no-block (λ t → f (skip t)) x

  -- Pulling back the differential that preserves positive count is
  -- exactly the nonempty-block deletion differential, on each
  -- decorated cell and arbitrary color-dependent coefficients.
  boundary : ∀ {m r} (f : R.C) j (as : Vec.Vec A r) (x : Cell m (suc r))
    → B.δ (pull f j as) x ≡ pull (R.δ f) j as x
  boundary f j as (skip x) = boundary f (suc j) as x
  boundary f j Vec.[] (end x) = no-block (λ _ → f j []) x
  boundary f j (a Vec.∷ as) (end x) = boundary (prefix f j (pos a)) (suc j) as x
    ∙ sym (pos-step f j a (raw (suc j) as x))
  boundary f j as (more x) = cong (pull f (suc j) as x +_) (cong₂ _+_
    (boundary (prefix f j unit) (suc j) as x)
    (cong (λ g → B.erase g x) (funExt (λ t → cong (eval f) (raw-end j as t)))
      ∙ erase-computes f j (suc j) as x)) ∙ sym (unit-step f j (raw (suc j) as x))
