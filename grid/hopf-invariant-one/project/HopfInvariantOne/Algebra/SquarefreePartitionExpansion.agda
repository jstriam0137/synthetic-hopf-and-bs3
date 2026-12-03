{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreePartitionExpansion where

-- Expanding primitive factors gives every disjoint two-slot partition
-- exactly once. The expansion theorem is valid in any commutative ring
-- and the F₂ Kronecker sum is exactly the previously checked exterior
-- multiplication coefficient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true; _and_; _⊕_; if_then_else_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as C

module Construction {ℓ : Level} (R : CommRing ℓ) where
  private
    module S = CommRingStr (R .snd)
    module T = RingTheory (CommRing→Ring R)

  partitionSum : (n : ℕ) → B.Mask n → (B.Mask n → B.Mask n → R .fst) → R .fst
  partitionSum zero tt f = f tt tt
  partitionSum (suc n) (false , c) f = partitionSum n c (λ a b → f (false , a) (false , b))
  partitionSum (suc n) (true , c) f = S._+_
    (partitionSum n c (λ a b → f (true , a) (false , b)))
    (partitionSum n c (λ a b → f (false , a) (true , b)))

  sum-cong : (n : ℕ) (c : B.Mask n) (f h : B.Mask n → B.Mask n → R .fst)
    → ((a b : B.Mask n) → f a b ≡ h a b) → partitionSum n c f ≡ partitionSum n c h
  sum-cong zero tt f h e = e tt tt
  sum-cong (suc n) (false , c) f h e = sum-cong n c _ _ (λ a b → e (false , a) (false , b))
  sum-cong (suc n) (true , c) f h e = cong₂ S._+_
    (sum-cong n c _ _ (λ a b → e (true , a) (false , b)))
    (sum-cong n c _ _ (λ a b → e (false , a) (true , b)))

  sum-zero : (n : ℕ) (c : B.Mask n) → partitionSum n c (λ _ _ → S.0r) ≡ S.0r
  sum-zero zero tt = refl
  sum-zero (suc n) (false , c) = sum-zero n c
  sum-zero (suc n) (true , c) = cong₂ S._+_ (sum-zero n c) (sum-zero n c) ∙ S.+IdL S.0r

  sum-scale : (n : ℕ) (c : B.Mask n) (x : R .fst) (f : B.Mask n → B.Mask n → R .fst)
    → S._·_ x (partitionSum n c f) ≡ partitionSum n c (λ a b → S._·_ x (f a b))
  sum-scale zero tt x f = refl
  sum-scale (suc n) (false , c) x f = sum-scale n c x (λ a b → f (false , a) (false , b))
  sum-scale (suc n) (true , c) x f = S.·DistR+ x _ _
    ∙ cong₂ S._+_ (sum-scale n c x (λ a b → f (true , a) (false , b)))
      (sum-scale n c x (λ a b → f (false , a) (true , b)))

  paint : (n : ℕ) → (Fin.Fin n → R .fst) → B.Mask n → R .fst
  paint zero v tt = S.1r
  paint (suc n) v (false , bits) = paint n (λ i → v (Fin.suc i)) bits
  paint (suc n) v (true , bits) = S._·_ (v Fin.zero) (paint n (λ i → v (Fin.suc i)) bits)

  private
    move-right : (x a b : R .fst) → S._·_ x (S._·_ a b) ≡ S._·_ a (S._·_ x b)
    move-right x a b = S.·Assoc x a b ∙ cong (S._· b) (S.·Comm x a) ∙ sym (S.·Assoc a x b)

  expansion : (n : ℕ) (c : B.Mask n) (left right : Fin.Fin n → R .fst)
    → paint n (λ i → S._+_ (left i) (right i)) c
      ≡ partitionSum n c (λ a b → S._·_ (paint n left a) (paint n right b))
  expansion zero tt left right = sym (S.·IdL S.1r)
  expansion (suc n) (false , c) left right = expansion n c (λ i → left (Fin.suc i)) (λ i → right (Fin.suc i))
  expansion (suc n) (true , c) left right =
    cong (S._·_ (S._+_ (left Fin.zero) (right Fin.zero))) (expansion n c l r)
    ∙ S.·DistL+ (left Fin.zero) (right Fin.zero) (partitionSum n c term)
    ∙ cong₂ S._+_
      (sum-scale n c (left Fin.zero) term ∙ sum-cong n c _ _
        (λ a b → S.·Assoc (left Fin.zero) (paint n l a) (paint n r b)))
      (sum-scale n c (right Fin.zero) term ∙ sum-cong n c _ _
        (λ a b → move-right (right Fin.zero) (paint n l a) (paint n r b)))
    where
    l r : Fin.Fin n → R .fst
    l i = left (Fin.suc i)
    r i = right (Fin.suc i)
    term : B.Mask n → B.Mask n → R .fst
    term a b = S._·_ (paint n l a) (paint n r b)

module Kronecker where
  private
    module E = Construction BoolCR
    module S = CommRingStr (BoolCR .snd)
    head-equal : (a b c d x y : Bool)
      → ((C.equalBit a c and x) and (C.equalBit b d and y))
        ≡ ((C.equalBit a c and C.equalBit b d) and (x and y))
    head-equal a b c d x y = group (C.equalBit a c) (C.equalBit b d) x y
      where
      group : (a b x y : Bool) → (a and x) and (b and y) ≡ (a and b) and (x and y)
      group false b x y = refl
      group true true x y = refl
      group true false false y = refl
      group true false true y = refl

    guarded : (n : ℕ) (c : B.Mask n) (guard : Bool) (f : B.Mask n → B.Mask n → Bool)
      → E.partitionSum n c (λ a b → guard and f a b) ≡ guard and E.partitionSum n c f
    guarded n c false f = E.sum-zero n c
    guarded n c true f = refl

    pairValue : (n : ℕ) → B.Mask n → B.Mask n → B.Mask n → B.Mask n → Bool
    pairValue n a b x y = C.equal n a x and C.equal n b y

    prefixed : (n : ℕ) (c a b : B.Mask n) (u v s t : Bool)
      → E.partitionSum n c (λ x y → pairValue (suc n) (u , a) (v , b) (s , x) (t , y))
        ≡ (C.equalBit u s and C.equalBit v t) and E.partitionSum n c (pairValue n a b)
    prefixed n c a b u v s t = E.sum-cong n c _ _
      (λ x y → head-equal u v s t (C.equal n a x) (C.equal n b y))
      ∙ guarded n c (C.equalBit u s and C.equalBit v t) (pairValue n a b)

    first-bit : (a b c x : Bool)
      → (if c then S._+_ ((C.equalBit a true and C.equalBit b false) and x)
                            ((C.equalBit a false and C.equalBit b true) and x)
              else ((C.equalBit a false and C.equalBit b false) and x))
        ≡ C.splitBit a b c and x
    first-bit false false false x = refl
    first-bit false false true x = refl
    first-bit false true false x = refl
    first-bit false true true x = refl
    first-bit true false false x = refl
    first-bit true false true x = S.+IdR x
    first-bit true true false x = refl
    first-bit true true true x = refl

  coefficient : (n : ℕ) (a b c : B.Mask n)
    → E.partitionSum n c (pairValue n a b) ≡ C.partition n a b c
  coefficient zero tt tt tt = refl
  coefficient (suc n) (a , xs) (b , ys) (false , zs) =
    prefixed n zs xs ys a b false false ∙ first-bit a b false (E.partitionSum n zs (pairValue n xs ys))
    ∙ cong (C.splitBit a b false and_) (coefficient n xs ys zs)
  coefficient (suc n) (a , xs) (b , ys) (true , zs) =
    cong₂ S._+_ (prefixed n zs xs ys a b true false) (prefixed n zs xs ys a b false true)
    ∙ first-bit a b true (E.partitionSum n zs (pairValue n xs ys))
    ∙ cong (C.splitBit a b true and_) (coefficient n xs ys zs)
