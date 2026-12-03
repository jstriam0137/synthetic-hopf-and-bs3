{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorPrimitiveDetection where

-- A primitive coefficient is one on precisely its singleton mask.
-- Consequently an ordered atomic cochain is exactly the Kronecker
-- function of its actual normalized squarefree tensor word.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (isSetBool; false≢true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Empty as Empty using ()
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Primitive
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Cochains

same-reflexive : (n : ℕ) (i : Fin.Fin n) → Primitive.same n i i ≡ true
same-reflexive zero ()
same-reflexive (suc n) Fin.zero = refl
same-reflexive (suc n) (Fin.suc i) = same-reflexive n i

mask-sound : (n : ℕ) (i : Fin.Fin n) (m : Squarefree.Mask n)
  → Primitive.linear n i .fst (Squarefree.monomial n m) ≡ true → m ≡ Primitive.atom n i .fst
mask-sound zero () m p
mask-sound (suc n) Fin.zero (false , m) p = Empty.rec
  (false≢true (sym (IsCommRingHom.pres0 (Augmentation.ring-augmentation n .snd)) ∙ p))
mask-sound (suc n) Fin.zero (true , m) p = cong (true ,_)
  (Product.empty-characterization n m (sym (Product.augmentation-monomial n m) ∙ p))
mask-sound (suc n) (Fin.suc i) (false , m) p = cong (false ,_) (mask-sound n i m p)
mask-sound (suc n) (Fin.suc i) (true , m) p = Empty.rec
  (false≢true (sym (IsGroupHom.pres1 (Primitive.linear n i .snd)) ∙ p))

private
  module BS = CommRingStr (BoolCR .snd)
  product-left : (a b : Bool) → BS._·_ a b ≡ true → a ≡ true
  product-left false b p = Empty.rec (false≢true p)
  product-left true b p = refl
  product-right : (a b : Bool) → BS._·_ a b ≡ true → b ≡ true
  product-right false b p = Empty.rec (false≢true p)
  product-right true b p = p

module Construction (n : ℕ) where
  module W = Cochains.Construction n
  module N = W.N

  value-self : (q : ℕ) (w : W.Word q) → W.value q w (W.factors q w) ≡ true
  value-self zero tt = refl
  value-self (suc q) (i , w) = cong₂ BS._·_
    (Primitive.linear-generator n i i ∙ same-reflexive n i) (value-self q w)

  value-sound : (q : ℕ) (w : W.Word q) (v : N.Word q) → W.value q w v ≡ true → v ≡ W.factors q w
  value-sound zero tt tt p = refl
  value-sound (suc q) (i , w) (a , v) p = cong₂ _,_
    (Σ≡Prop (λ m → isSetBool _ _) (mask-sound n i (a .fst)
      (product-left (Primitive.linear n i .fst (Squarefree.monomial n (a .fst))) (W.value q w v) p)))
    (value-sound q w v (product-right (Primitive.linear n i .fst (Squarefree.monomial n (a .fst))) (W.value q w v) p))

  value-other : (q : ℕ) (w : W.Word q) (v : N.Word q) → ¬ v ≡ W.factors q w → W.value q w v ≡ false
  value-other q w v unequal = cases (W.value q w v) refl
    where
    cases : (b : Bool) → W.value q w v ≡ b → W.value q w v ≡ false
    cases false same = same
    cases true same = Empty.rec (unequal (value-sound q w v same))
