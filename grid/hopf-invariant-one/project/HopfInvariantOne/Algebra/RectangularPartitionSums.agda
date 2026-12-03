{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularPartitionSums where

-- Disjoint partitions in several independent generator rows. The
-- genuine ring sum factors for separable functions, and the product
-- of the elementary primitive coproducts expands into the rowwise
-- two-slot partition sum with no enumeration or choice hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Tactics.CommRingSolver using (solve!)
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.SquarefreePartitionExpansion as Split

consRow : {g b : ℕ} → B.Mask b → (Fin.Fin g → B.Mask b) → Fin.Fin (suc g) → B.Mask b
consRow a f Fin.zero = a
consRow a f (Fin.suc i) = f i

module Construction {ℓ : Level} (R : CommRing ℓ) where
  module E = Split.Construction R
  private
    module S = CommRingStr (R .snd)
    module T = RingTheory (CommRing→Ring R)

  productFin : (n : ℕ) → (Fin.Fin n → R .fst) → R .fst
  productFin zero f = S.1r
  productFin (suc n) f = S._·_ (f Fin.zero) (productFin n (λ i → f (Fin.suc i)))

  product-cong : (n : ℕ) (f h : Fin.Fin n → R .fst)
    → ((i : Fin.Fin n) → f i ≡ h i) → productFin n f ≡ productFin n h
  product-cong zero f h same = refl
  product-cong (suc n) f h same = cong₂ S._·_ (same Fin.zero)
    (product-cong n (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i)) (λ i → same (Fin.suc i)))

  partition : (g b : ℕ) → (Fin.Fin g → B.Mask b)
    → ((Fin.Fin g → B.Mask b) → (Fin.Fin g → B.Mask b) → R .fst) → R .fst
  partition zero b rows f = f (λ ()) (λ ())
  partition (suc g) b rows f = E.partitionSum b (rows Fin.zero)
    (λ a d → partition g b (λ i → rows (Fin.suc i)) (λ as ds → f (consRow a as) (consRow d ds)))

  congruence : (g b : ℕ) (rows : Fin.Fin g → B.Mask b)
    (f h : (Fin.Fin g → B.Mask b) → (Fin.Fin g → B.Mask b) → R .fst)
    → ((a d : Fin.Fin g → B.Mask b) → f a d ≡ h a d)
    → partition g b rows f ≡ partition g b rows h
  congruence zero b rows f h same = same (λ ()) (λ ())
  congruence (suc g) b rows f h same = E.sum-cong b (rows Fin.zero) _ _ λ a d →
    congruence g b (λ i → rows (Fin.suc i)) _ _ (λ as ds → same (consRow a as) (consRow d ds))

  scale : (g b : ℕ) (rows : Fin.Fin g → B.Mask b) (x : R .fst)
    (f : (Fin.Fin g → B.Mask b) → (Fin.Fin g → B.Mask b) → R .fst)
    → S._·_ x (partition g b rows f) ≡ partition g b rows (λ a d → S._·_ x (f a d))
  scale zero b rows x f = refl
  scale (suc g) b rows x f = E.sum-scale b (rows Fin.zero) x _
    ∙ E.sum-cong b (rows Fin.zero) _ _ (λ a d →
       scale g b (λ i → rows (Fin.suc i)) x (λ as ds → f (consRow a as) (consRow d ds)))

  private
    interchange : (a b c d : R .fst) → S._·_ (S._·_ a b) (S._·_ c d) ≡ S._·_ (S._·_ a c) (S._·_ b d)
    interchange a b c d = solve! R

    sum-scale-right : (b : ℕ) (c : B.Mask b) (x : R .fst) (f : B.Mask b → B.Mask b → R .fst)
      → S._·_ (E.partitionSum b c f) x ≡ E.partitionSum b c (λ a d → S._·_ (f a d) x)
    sum-scale-right b c x f = S.·Comm (E.partitionSum b c f) x ∙ E.sum-scale b c x f
      ∙ E.sum-cong b c _ _ (λ a d → S.·Comm x (f a d))

  product-sums : (g b : ℕ) (rows : Fin.Fin g → B.Mask b)
    (term : Fin.Fin g → B.Mask b → B.Mask b → R .fst)
    → productFin g (λ i → E.partitionSum b (rows i) (term i))
      ≡ partition g b rows (λ as ds → productFin g (λ i → term i (as i) (ds i)))
  product-sums zero b rows term = refl
  product-sums (suc g) b rows term =
    cong (S._·_ (E.partitionSum b (rows Fin.zero) (term Fin.zero))) (product-sums g b tail pieces)
    ∙ sum-scale-right b (rows Fin.zero) (partition g b tail rest) (term Fin.zero)
    ∙ E.sum-cong b (rows Fin.zero) _ _ (λ a d → scale g b tail (term Fin.zero a d) rest)
    where
    tail : Fin.Fin g → B.Mask b
    tail i = rows (Fin.suc i)
    pieces : Fin.Fin g → B.Mask b → B.Mask b → R .fst
    pieces i = term (Fin.suc i)
    rest : (Fin.Fin g → B.Mask b) → (Fin.Fin g → B.Mask b) → R .fst
    rest as ds = productFin g (λ i → pieces i (as i) (ds i))

  separate : (g : ℕ) (f h : Fin.Fin g → R .fst)
    → productFin g (λ i → S._·_ (f i) (h i)) ≡ S._·_ (productFin g f) (productFin g h)
  separate zero f h = sym (S.·IdL S.1r)
  separate (suc g) f h = cong (S._·_ (S._·_ (f Fin.zero) (h Fin.zero)))
    (separate g (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i)))
    ∙ interchange (f Fin.zero) (h Fin.zero)
      (productFin g (λ i → f (Fin.suc i))) (productFin g (λ i → h (Fin.suc i)))

  separated-sums : (g b : ℕ) (rows : Fin.Fin g → B.Mask b)
    (left right : Fin.Fin g → B.Mask b → R .fst)
    → productFin g (λ i → E.partitionSum b (rows i) (λ a d → S._·_ (left i a) (right i d)))
      ≡ partition g b rows (λ as ds → S._·_ (productFin g (λ i → left i (as i)))
          (productFin g (λ i → right i (ds i))))
  separated-sums g b rows left right = product-sums g b rows (λ i a d → S._·_ (left i a) (right i d))
    ∙ congruence g b rows _ _ (λ as ds → separate g (λ i → left i (as i)) (λ i → right i (ds i)))
