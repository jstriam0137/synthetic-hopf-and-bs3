{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularPartitionCoefficients where

-- The F₂ coefficient of the rowwise disjoint-partition sum is exactly
-- the exterior multiplication coefficient of the packed masks, using
-- the actual Fin product equivalence and the exact ring coefficient map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.ExteriorTensorBasis as Exterior
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as C
import HopfInvariantOne.Algebra.SquarefreeRectangles as F
import HopfInvariantOne.Algebra.SquarefreePartitionExpansion as BitSum
import HopfInvariantOne.Algebra.RectangularPartitionSums as RowSum
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as All

private
  and-left : (a b : Bool) → a and b ≡ true → a ≡ true
  and-left false b p = Empty.rec (false≢true p)
  and-left true b p = refl
  and-right : (a b : Bool) → a and b ≡ true → b ≡ true
  and-right false b p = Empty.rec (false≢true p)
  and-right true b p = p

  bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext false false f h = refl
  bool-ext false true f h = Empty.rec (false≢true (h refl))
  bool-ext true false f h = Empty.rec (false≢true (f refl))
  bool-ext true true f h = refl

partition-at : (n : ℕ) (a b c : B.Mask n) → C.partition n a b c ≡ true
  → (i : Fin.Fin n) → C.splitBit (F.lookup n a i) (F.lookup n b i) (F.lookup n c i) ≡ true
partition-at zero a b c p ()
partition-at (suc n) (u , a) (v , b) (w , c) p Fin.zero = and-left (C.splitBit u v w) (C.partition n a b c) p
partition-at (suc n) (u , a) (v , b) (w , c) p (Fin.suc i) =
  partition-at n a b c (and-right (C.splitBit u v w) (C.partition n a b c) p) i

partition-from : (n : ℕ) (a b c : B.Mask n)
  → ((i : Fin.Fin n) → C.splitBit (F.lookup n a i) (F.lookup n b i) (F.lookup n c i) ≡ true)
  → C.partition n a b c ≡ true
partition-from zero tt tt tt p = refl
partition-from (suc n) (u , a) (v , b) (w , c) p = cong₂ _and_ (p Fin.zero)
  (partition-from n a b c (λ i → p (Fin.suc i)))

module Construction (g b : ℕ) where
  module Pack = F.Rectangle g b
  private module E = RowSum.Construction BoolCR

  rowPartition : Pack.Rows → Pack.Rows → Pack.Rows → Bool
  rowPartition a d c = All.allFin g (λ i → C.partition b (a i) (d i) (c i))

  private
    point : (a d c : Pack.Rows) (i : Fin.Fin g) (j : Fin.Fin b)
      → C.splitBit (F.lookup (g · b) (Pack.pack a) (Pack.indices .fst (i , j)))
          (F.lookup (g · b) (Pack.pack d) (Pack.indices .fst (i , j)))
          (F.lookup (g · b) (Pack.pack c) (Pack.indices .fst (i , j)))
        ≡ C.splitBit (F.lookup b (a i) j) (F.lookup b (d i) j) (F.lookup b (c i) j)
    point a d c i j k = C.splitBit (Pack.lookup-pack a i j k) (Pack.lookup-pack d i j k) (Pack.lookup-pack c i j k)

  packed-partition : (a d c : Pack.Rows)
    → rowPartition a d c ≡ C.partition (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c)
  packed-partition a d c = bool-ext _ _ forward backward
    where
    at : Fin.Fin (g · b) → Bool
    at x = C.splitBit (F.lookup (g · b) (Pack.pack a) x) (F.lookup (g · b) (Pack.pack d) x)
      (F.lookup (g · b) (Pack.pack c) x)
    forward : rowPartition a d c ≡ true → C.partition (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c) ≡ true
    forward p = partition-from (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c) λ t →
      let i = invEq Pack.indices t .fst ; j = invEq Pack.indices t .snd in
      cong at (sym (secEq Pack.indices t)) ∙ point a d c i j
        ∙ partition-at b (a i) (d i) (c i) (All.all-sound g _ p i) j
    backward : C.partition (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c) ≡ true → rowPartition a d c ≡ true
    backward p = All.all-complete g _ λ i → partition-from b (a i) (d i) (c i) λ j →
      sym (point a d c i j) ∙ partition-at (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c) p (Pack.indices .fst (i , j))

  equalRows : Pack.Rows → Pack.Rows → Bool
  equalRows a d = All.allFin g (λ i → C.equal b (a i) (d i))

  equalRows-self : (a : Pack.Rows) → equalRows a a ≡ true
  equalRows-self a = All.all-complete g _ (λ i → C.equal-self b (a i))

  equalRows-sound : (a d : Pack.Rows) → equalRows a d ≡ true → a ≡ d
  equalRows-sound a d p = funExt λ i → C.equal-sound b (a i) (d i) (All.all-sound g _ p i)

  private
    product-all : (n : ℕ) (f : Fin.Fin n → Bool) → E.productFin n f ≡ All.allFin n f
    product-all zero f = refl
    product-all (suc n) f = cong (f Fin.zero and_) (product-all n (λ i → f (Fin.suc i)))

  coefficient : (a d c : Pack.Rows)
    → E.partition g b c (λ x y → equalRows a x and equalRows d y)
      ≡ C.partition (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c)
  coefficient a d c = E.congruence g b c _ _
    (λ x y → sym (cong₂ _and_ (product-all g (λ i → C.equal b (a i) (x i)))
      (product-all g (λ i → C.equal b (d i) (y i)))))
    ∙ sym (E.separated-sums g b c (λ i → C.equal b (a i)) (λ i → C.equal b (d i)))
    ∙ E.product-cong g _ _ (λ i → BitSum.Kronecker.coefficient b (a i) (d i) (c i))
    ∙ product-all g (λ i → C.partition b (a i) (d i) (c i)) ∙ packed-partition a d c

  exterior-coefficient : (a d c : Pack.Rows)
    → E.partition g b c (λ x y → equalRows a x and equalRows d y)
      ≡ C.Actual.coefficient (g · b) (Pack.pack c) .fst
        (CommRingStr._·_ (Exterior.Ring (g · b) .snd)
          (B.monomial (g · b) (Pack.pack a)) (B.monomial (g · b) (Pack.pack d)))
  exterior-coefficient a d c = coefficient a d c ∙ sym (C.Actual.multiplication-matrix (g · b) (Pack.pack a) (Pack.pack d) (Pack.pack c))
