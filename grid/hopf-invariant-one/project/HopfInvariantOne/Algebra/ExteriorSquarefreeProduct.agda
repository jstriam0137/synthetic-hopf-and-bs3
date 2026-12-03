{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorSquarefreeProduct where

-- Exact multiplication and augmentation of the actual squarefree
-- exterior basis. Overlapping masks multiply to zero; disjoint masks
-- multiply to their union. Nonempty masks stay in the augmentation
-- ideal under every nonzero such product.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true; if_then_else_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as A

prefix : (n : ℕ) → Bool → Maybe (B.Mask n) → Maybe (B.Mask (suc n))
prefix n b nothing = nothing
prefix n b (just m) = just (b , m)

product : (n : ℕ) → B.Mask n → B.Mask n → Maybe (B.Mask n)
product zero m l = just tt
product (suc n) (false , m) (false , l) = prefix n false (product n m l)
product (suc n) (false , m) (true , l) = prefix n true (product n m l)
product (suc n) (true , m) (false , l) = prefix n true (product n m l)
product (suc n) (true , m) (true , l) = nothing

value : (n : ℕ) → Maybe (B.Mask n) → E.Ring n .fst
value n nothing = CommRingStr.0r (E.Ring n .snd)
value n (just m) = B.monomial n m

private
  prefix-value : (n : ℕ) (b : Bool) (m : Maybe (B.Mask n))
    → value (suc n) (prefix n b m)
      ≡ (if b then B.Coefficient.linear n else B.Coefficient.constant n) .fst (value n m)
  prefix-value n false nothing = refl
  prefix-value n true nothing = refl
  prefix-value n false (just m) = refl
  prefix-value n true (just m) = refl

module Products (n : ℕ) where
  private
    module R = CommRingStr (E.Ring n .snd)
    module RT = RingTheory (CommRing→Ring (E.Ring n))
    module D = CommRingStr (E.Ring (suc n) .snd)
    c = B.Coefficient.constant n .fst
    u = B.Coefficient.linear n .fst

  constant-constant : (x y : E.Ring n .fst) → D._·_ (c x) (c y) ≡ c (R._·_ x y)
  constant-constant x y = ΣPathP (refl ,
    cong₂ R._+_ (RT.0LeftAnnihilates y) (RT.0RightAnnihilates x) ∙ R.+IdL R.0r)

  constant-linear : (x y : E.Ring n .fst) → D._·_ (c x) (u y) ≡ u (R._·_ x y)
  constant-linear x y = ΣPathP (RT.0RightAnnihilates x ,
    cong (λ z → R._+_ z (R._·_ x y)) (RT.0LeftAnnihilates R.0r) ∙ R.+IdL (R._·_ x y))

  linear-constant : (x y : E.Ring n .fst) → D._·_ (u x) (c y) ≡ u (R._·_ x y)
  linear-constant x y = ΣPathP (RT.0LeftAnnihilates y ,
    cong (R._+_ (R._·_ x y)) (RT.0LeftAnnihilates R.0r) ∙ R.+IdR (R._·_ x y))

  linear-linear : (x y : E.Ring n .fst) → D._·_ (u x) (u y) ≡ D.0r
  linear-linear x y = ΣPathP (RT.0LeftAnnihilates R.0r ,
    cong₂ R._+_ (RT.0RightAnnihilates x) (RT.0LeftAnnihilates y) ∙ R.+IdL R.0r)

product-value : (n : ℕ) (m l : B.Mask n)
  → CommRingStr._·_ (E.Ring n .snd) (B.monomial n m) (B.monomial n l) ≡ value n (product n m l)
product-value zero m l = refl
product-value (suc n) (false , m) (false , l) = Products.constant-constant n (B.monomial n m) (B.monomial n l)
  ∙ cong (B.Coefficient.constant n .fst) (product-value n m l) ∙ sym (prefix-value n false (product n m l))
product-value (suc n) (false , m) (true , l) = Products.constant-linear n (B.monomial n m) (B.monomial n l)
  ∙ cong (B.Coefficient.linear n .fst) (product-value n m l) ∙ sym (prefix-value n true (product n m l))
product-value (suc n) (true , m) (false , l) = Products.linear-constant n (B.monomial n m) (B.monomial n l)
  ∙ cong (B.Coefficient.linear n .fst) (product-value n m l) ∙ sym (prefix-value n true (product n m l))
product-value (suc n) (true , m) (true , l) = Products.linear-linear n (B.monomial n m) (B.monomial n l)

isEmpty : (n : ℕ) → B.Mask n → Bool
isEmpty zero m = true
isEmpty (suc n) (false , m) = isEmpty n m
isEmpty (suc n) (true , m) = false

augmentation-monomial : (n : ℕ) (m : B.Mask n)
  → A.ring-augmentation n .fst (B.monomial n m) ≡ isEmpty n m
augmentation-monomial zero m = refl
augmentation-monomial (suc n) (false , m) = augmentation-monomial n m
augmentation-monomial (suc n) (true , m) = IsCommRingHom.pres0 (A.ring-augmentation n .snd)

empty-monomial : (n : ℕ) → B.monomial n (B.emptyMask n) ≡ CommRingStr.1r (E.Ring n .snd)
empty-monomial zero = refl
empty-monomial (suc n) = cong (B.Coefficient.constant n .fst) (empty-monomial n)

empty-characterization : (n : ℕ) (m : B.Mask n) → isEmpty n m ≡ true → m ≡ B.emptyMask n
empty-characterization zero tt p = refl
empty-characterization (suc n) (false , m) p = cong (false ,_) (empty-characterization n m p)
empty-characterization (suc n) (true , m) p = Empty.rec (false≢true p)

Nonempty : ℕ → Type₀
Nonempty n = Σ[ m ∈ B.Mask n ] isEmpty n m ≡ false

nonempty-product : (n : ℕ) (m l k : B.Mask n)
  → isEmpty n m ≡ false → product n m l ≡ just k → isEmpty n k ≡ false
nonempty-product n m l k nonempty same = sym (augmentation-monomial n k)
  ∙ cong (A.ring-augmentation n .fst) (sym (cong (value n) same))
  ∙ cong (A.ring-augmentation n .fst) (sym (product-value n m l))
  ∙ IsCommRingHom.pres· (A.ring-augmentation n .snd) (B.monomial n m) (B.monomial n l)
  ∙ cong₂ (CommRingStr._·_ (BoolCR .snd)) (augmentation-monomial n m ∙ nonempty) (augmentation-monomial n l)
