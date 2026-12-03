{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarCofaceRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-sucℕ; ≤-trans; <-irrefl)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell)
import HopfInvariantOne.Algebra.ColoredCobarSplitDifferential as Split
import HopfInvariantOne.Algebra.ColoredCobarFromCofaceSquare as Comparison
import HopfInvariantOne.Algebra.ColoredCobarFiniteRows as Rows
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Finite

-- Every finite cochain extends to the explicit list-of-colors formula.
-- Hence it suffices to supply square-zero of those actual cofaces only
-- on rows selected from these m colors.
module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module R = Rows.At A V twice
  module S = Split.At A combine V twice
  module K = Comparison.At A combine V twice m
  open Finite.At A combine V twice m using (module Q; module B; cz; dC; Colored)
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +Comm)
  Family = (r : ℕ) → Q.W m r
  take : ∀ j n → Family → Colored j n
  take j zero f = tt
  take j (suc n) f = f j , take (suc j) n f

  private
    overwrite : (j : ℕ) → Q.W m j → Family → Family
    overwrite j v f k with discreteℕ j k
    ... | yes e = subst (Q.W m) e v
    ... | no ne = f k
    same : ∀ j v f → overwrite j v f j ≡ v
    same j v f with discreteℕ j j
    ... | yes p = cong (λ e → subst (Q.W m) e v) (isSetℕ j j p refl) ∙ substRefl {B = Q.W m} v
    ... | no ne = rec (ne refl)
    different : ∀ j v f k → (j ≡ k → ⊥) → overwrite j v f k ≡ f k
    different j v f k neq with discreteℕ j k
    ... | yes e = rec (neq e)
    ... | no ne = refl

    take-agree : ∀ j n (f g : Family) → (∀ k → j ≤ k → f k ≡ g k) → take j n f ≡ take j n g
    take-agree j zero f g h = refl
    take-agree j (suc n) f g h = ΣPathP (h j ≤-refl , take-agree (suc j) n f g (λ k p → h k (≤-trans ≤-sucℕ p)))
    extend : ∀ j n → Colored j n → Family
    extend j zero tt k t x = 0g
    extend j (suc n) (v , vs) = overwrite j v (extend (suc j) n vs)
    take-extend : ∀ j n c → take j n (extend j n c) ≡ c
    take-extend j zero tt = refl
    take-extend j (suc n) (v , vs) = ΣPathP (same j v (extend (suc j) n vs)
      , take-agree (suc j) n (extend j (suc n) (v , vs)) (extend (suc j) n vs)
        (λ k lt → different j v (extend (suc j) n vs) k (λ e → <-irrefl (subst (suc j ≤_) (sym e) lt)))
        ∙ take-extend (suc j) n vs)

  read : ∀ j n → S.D.C → Colored j n
  read j n f = take j n (λ r as → S.G.pull f zero as)
  expand : Colored zero m → S.D.C
  expand c = R.extension m zero (λ where (r , x , as) → extend zero m c r as x)
  read-expand : ∀ c → read zero m (expand c) ≡ c
  read-expand c = take-agree zero m (λ r as → S.G.pull (expand c) zero as) (extend zero m c)
    (λ r p → funExt (λ as → funExt (R.restrict-extension zero (λ where (k , x , ts) → extend zero m c k ts x) as)))
    ∙ take-extend zero m c

  private
    read-δ : ∀ j n f (u : Q.W m j)
      → (∀ as x → u as x + B.δ (S.G.pull f zero as) x ≡ S.G.pull (S.D.δ f) zero as x)
      → dC j n u (read j n f) ≡ read j n (S.D.δ f)
    read-δ j zero f u h = refl
    read-δ j (suc n) f u h = ΣPathP (funExt (λ as → funExt (h as))
      , read-δ (suc j) n f (Q.c-step (λ as → S.G.pull f zero as))
        (λ as x → +Comm (Q.c-step (λ ts → S.G.pull f zero ts) as x) (B.δ (S.G.pull f zero as) x)
          ∙ sym (S.full-coordinate f zero as x)))
  differential : ∀ f → K.δ (read zero m f) ≡ read zero m (S.D.δ f)
  differential f = read-δ zero m f (λ _ _ → 0g) λ where Vec.[] x → +IdL _ ∙ sym (S.zero-coordinate f zero x)

  CofaceSquare = ∀ (f : S.D.C) {r} (as : Vec.Vec A r) (x : Cell m (suc r))
    → S.G.pull (S.D.δ (S.D.δ f)) zero as x ≡ 0g
  private
    reads-zero : ∀ j n f → (∀ r (as : Vec.Vec A r) (x : Cell m (suc r)) → S.G.pull f zero as x ≡ 0g) → read j n f ≡ cz j n
    reads-zero j zero f h = refl
    reads-zero j (suc n) f h = ΣPathP (funExt (λ as → funExt (h j as)) , reads-zero (suc j) n f h)
  finite-square : CofaceSquare → K.ColoredSquare
  finite-square sq c = sym (cong (λ z → K.δ (K.δ z)) (read-expand c))
    ∙ cong K.δ (differential f) ∙ differential (S.D.δ f) ∙ reads-zero zero m (S.D.δ (S.D.δ f)) (λ r → sq f)
    where f = expand c
