{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeRectangles where

-- The actual exterior masks are finite Boolean functions. Rectangular
-- generator/bit masks are flattened using the pinned Fin product
-- equivalence, with exact coordinate and empty-mask equations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.Data.FinData.Base as Fin
import Cubical.Data.FinData.Properties as FinProperties
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask; emptyMask)
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product

lookup : (n : ℕ) → Mask n → Fin.Fin n → Bool
lookup zero tt ()
lookup (suc n) (b , m) Fin.zero = b
lookup (suc n) (b , m) (Fin.suc i) = lookup n m i

tabulate : (n : ℕ) → (Fin.Fin n → Bool) → Mask n
tabulate zero f = tt
tabulate (suc n) f = f Fin.zero , tabulate n (λ i → f (Fin.suc i))

lookup-tabulate : (n : ℕ) (f : Fin.Fin n → Bool) (i : Fin.Fin n)
  → lookup n (tabulate n f) i ≡ f i
lookup-tabulate zero f ()
lookup-tabulate (suc n) f Fin.zero = refl
lookup-tabulate (suc n) f (Fin.suc i) = lookup-tabulate n (λ j → f (Fin.suc j)) i

tabulate-lookup : (n : ℕ) (m : Mask n) → tabulate n (lookup n m) ≡ m
tabulate-lookup zero tt = refl
tabulate-lookup (suc n) (b , m) = cong (b ,_) (tabulate-lookup n m)

mask-ext : (n : ℕ) (m l : Mask n)
  → ((i : Fin.Fin n) → lookup n m i ≡ lookup n l i) → m ≡ l
mask-ext n m l p = sym (tabulate-lookup n m)
  ∙ cong (tabulate n) (funExt p) ∙ tabulate-lookup n l

functionEquivalence : (n : ℕ) → Mask n ≃ (Fin.Fin n → Bool)
functionEquivalence n = isoToEquiv (iso (lookup n) (tabulate n)
  (λ f → funExt (lookup-tabulate n f)) (tabulate-lookup n))

lookup-empty : (n : ℕ) (i : Fin.Fin n) → lookup n (emptyMask n) i ≡ false
lookup-empty zero ()
lookup-empty (suc n) Fin.zero = refl
lookup-empty (suc n) (Fin.suc i) = lookup-empty n i

all-false-empty : (n : ℕ) (m : Mask n)
  → ((i : Fin.Fin n) → lookup n m i ≡ false) → m ≡ emptyMask n
all-false-empty n m p = mask-ext n m (emptyMask n) (λ i → p i ∙ sym (lookup-empty n i))

empty-isEmpty : (n : ℕ) → Product.isEmpty n (emptyMask n) ≡ true
empty-isEmpty zero = refl
empty-isEmpty (suc n) = empty-isEmpty n

module Rectangle (g b : ℕ) where
  Rows : Type₀
  Rows = Fin.Fin g → Mask b

  indices : (Fin.Fin g × Fin.Fin b) ≃ Fin.Fin (g · b)
  indices = FinProperties.FinProdChar.Equiv g b

  pack : Rows → Mask (g · b)
  pack rows = tabulate (g · b) λ t → lookup b (rows (invEq indices t .fst)) (invEq indices t .snd)

  unpack : Mask (g · b) → Rows
  unpack m i = tabulate b λ j → lookup (g · b) m (indices .fst (i , j))

  lookup-pack : (rows : Rows) (i : Fin.Fin g) (j : Fin.Fin b)
    → lookup (g · b) (pack rows) (indices .fst (i , j)) ≡ lookup b (rows i) j
  lookup-pack rows i j = lookup-tabulate (g · b)
    (λ t → lookup b (rows (invEq indices t .fst)) (invEq indices t .snd)) (indices .fst (i , j))
    ∙ cong (λ t → lookup b (rows (t .fst)) (t .snd)) (retEq indices (i , j))

  lookup-unpack : (m : Mask (g · b)) (i : Fin.Fin g) (j : Fin.Fin b)
    → lookup b (unpack m i) j ≡ lookup (g · b) m (indices .fst (i , j))
  lookup-unpack m i j = lookup-tabulate b (λ k → lookup (g · b) m (indices .fst (i , k))) j

  unpack-pack : (rows : Rows) → unpack (pack rows) ≡ rows
  unpack-pack rows = funExt λ i → mask-ext b (unpack (pack rows) i) (rows i)
    (λ j → lookup-unpack (pack rows) i j ∙ lookup-pack rows i j)

  pack-unpack : (m : Mask (g · b)) → pack (unpack m) ≡ m
  pack-unpack m = mask-ext (g · b) (pack (unpack m)) m λ t →
    lookup-tabulate (g · b)
      (λ u → lookup b (unpack m (invEq indices u .fst)) (invEq indices u .snd)) t
    ∙ lookup-unpack m (invEq indices t .fst) (invEq indices t .snd)
    ∙ cong (lookup (g · b) m) (secEq indices t)

  equivalence : Rows ≃ Mask (g · b)
  equivalence = isoToEquiv (iso pack unpack pack-unpack unpack-pack)

  pack-injective : (rows other : Rows) → pack rows ≡ pack other → rows ≡ other
  pack-injective rows other p = sym (unpack-pack rows) ∙ cong unpack p ∙ unpack-pack other

  emptyRows : Rows
  emptyRows i = emptyMask b

  pack-empty : pack emptyRows ≡ emptyMask (g · b)
  pack-empty = all-false-empty (g · b) (pack emptyRows) λ t →
    lookup-tabulate (g · b)
      (λ u → lookup b (emptyMask b) (invEq indices u .snd)) t
    ∙ lookup-empty b (invEq indices t .snd)

  unpack-empty : unpack (emptyMask (g · b)) ≡ emptyRows
  unpack-empty = sym (cong unpack pack-empty) ∙ unpack-pack emptyRows

  pack-empty→rows-empty : (rows : Rows) → pack rows ≡ emptyMask (g · b)
    → (i : Fin.Fin g) → rows i ≡ emptyMask b
  pack-empty→rows-empty rows p i = cong (λ f → f i)
    (sym (unpack-pack rows) ∙ cong unpack p ∙ unpack-empty)

  rows-empty→pack-empty : (rows : Rows)
    → ((i : Fin.Fin g) → rows i ≡ emptyMask b)
    → pack rows ≡ emptyMask (g · b)
  rows-empty→pack-empty rows p = cong pack (funExt p) ∙ pack-empty
