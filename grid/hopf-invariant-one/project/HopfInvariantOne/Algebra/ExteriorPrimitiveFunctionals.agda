{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals where

-- The actual coefficient of each individual exterior generator is an
-- additive augmentation derivation. The singleton squarefree masks are
-- its dual basis, and every product of two augmentation-ideal elements
-- is killed. These are genuine functionals on the iterated dual ring.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product

private
  module BS = CommRingStr (BoolCR .snd)
  module BT = RingTheory (CommRing→Ring BoolCR)

augmentation : (n : ℕ) → AbGroupHom (E.Coefficient n) AC.Scalars
augmentation n = Augmentation.ring-augmentation n .fst , makeIsGroupHom
  (IsCommRingHom.pres+ (Augmentation.ring-augmentation n .snd))

linear : (n : ℕ) → Fin.Fin n → AbGroupHom (E.Coefficient n) AC.Scalars
linear zero ()
linear (suc n) Fin.zero = compGroupHom (Squarefree.Coefficient.second n) (augmentation n)
linear (suc n) (Fin.suc i) = compGroupHom (Squarefree.Coefficient.first n) (linear n i)

derivation : (n : ℕ) (i : Fin.Fin n) (r s : E.Ring n .fst)
  → linear n i .fst (CommRingStr._·_ (E.Ring n .snd) r s)
    ≡ BS._+_ (BS._·_ (augmentation n .fst r) (linear n i .fst s))
        (BS._·_ (linear n i .fst r) (augmentation n .fst s))
derivation zero () r s
derivation (suc n) Fin.zero (r₀ , r₁) (s₀ , s₁) = IsCommRingHom.pres+
    (Augmentation.ring-augmentation n .snd)
    (CommRingStr._·_ (E.Ring n .snd) r₁ s₀) (CommRingStr._·_ (E.Ring n .snd) r₀ s₁)
  ∙ cong₂ BS._+_ (IsCommRingHom.pres· (Augmentation.ring-augmentation n .snd) r₁ s₀)
    (IsCommRingHom.pres· (Augmentation.ring-augmentation n .snd) r₀ s₁)
  ∙ BS.+Comm (BS._·_ (augmentation n .fst r₁) (augmentation n .fst s₀))
    (BS._·_ (augmentation n .fst r₀) (augmentation n .fst s₁))
derivation (suc n) (Fin.suc i) r s = derivation n i (r .fst) (s .fst)

linear-unit : (n : ℕ) (i : Fin.Fin n) → linear n i .fst (CommRingStr.1r (E.Ring n .snd)) ≡ false
linear-unit zero ()
linear-unit (suc n) Fin.zero = IsCommRingHom.pres0 (Augmentation.ring-augmentation n .snd)
linear-unit (suc n) (Fin.suc i) = linear-unit n i

atom : (n : ℕ) → Fin.Fin n → Product.Nonempty n
atom zero ()
atom (suc n) Fin.zero = (true , Squarefree.emptyMask n) , refl
atom (suc n) (Fin.suc i) = (false , atom n i .fst) , atom n i .snd

generator : (n : ℕ) → Fin.Fin n → E.Ring n .fst
generator n i = Squarefree.monomial n (atom n i .fst)

augmentation-generator : (n : ℕ) (i : Fin.Fin n) → augmentation n .fst (generator n i) ≡ false
augmentation-generator n i = Product.augmentation-monomial n (atom n i .fst) ∙ atom n i .snd

same : (n : ℕ) → Fin.Fin n → Fin.Fin n → Bool
same zero () j
same (suc n) Fin.zero Fin.zero = true
same (suc n) Fin.zero (Fin.suc j) = false
same (suc n) (Fin.suc i) Fin.zero = false
same (suc n) (Fin.suc i) (Fin.suc j) = same n i j

linear-generator : (n : ℕ) (i j : Fin.Fin n) → linear n i .fst (generator n j) ≡ same n i j
linear-generator zero () j
linear-generator (suc n) Fin.zero Fin.zero = cong (augmentation n .fst) (Product.empty-monomial n)
  ∙ IsCommRingHom.pres1 (Augmentation.ring-augmentation n .snd)
linear-generator (suc n) Fin.zero (Fin.suc j) = IsCommRingHom.pres0 (Augmentation.ring-augmentation n .snd)
linear-generator (suc n) (Fin.suc i) Fin.zero = IsGroupHom.pres1 (linear n i .snd)
linear-generator (suc n) (Fin.suc i) (Fin.suc j) = linear-generator n i j

product-vanishes : (n : ℕ) (i : Fin.Fin n) (r s : E.Ring n .fst)
  → augmentation n .fst r ≡ false → augmentation n .fst s ≡ false
  → linear n i .fst (CommRingStr._·_ (E.Ring n .snd) r s) ≡ false
product-vanishes n i r s r-zero s-zero = derivation n i r s
  ∙ cong₂ BS._+_
    (cong (λ b → BS._·_ b (linear n i .fst s)) r-zero ∙ BT.0LeftAnnihilates (linear n i .fst s))
    (cong (BS._·_ (linear n i .fst r)) s-zero ∙ BT.0RightAnnihilates (linear n i .fst r))

nonempty-product-vanishes : (n : ℕ) (i : Fin.Fin n) (a b : Product.Nonempty n)
  → linear n i .fst (CommRingStr._·_ (E.Ring n .snd)
      (Squarefree.monomial n (a .fst)) (Squarefree.monomial n (b .fst))) ≡ false
nonempty-product-vanishes n i a b = product-vanishes n i
  (Squarefree.monomial n (a .fst)) (Squarefree.monomial n (b .fst))
  (Product.augmentation-monomial n (a .fst) ∙ a .snd)
  (Product.augmentation-monomial n (b .fst) ∙ b .snd)

generator-product : (n : ℕ) (i j : Fin.Fin n) (r : E.Ring n .fst)
  → linear n i .fst (CommRingStr._·_ (E.Ring n .snd) (generator n j) r)
    ≡ BS._·_ (same n i j) (augmentation n .fst r)
generator-product n i j r = derivation n i (generator n j) r
  ∙ cong₂ BS._+_
    (cong (λ b → BS._·_ b (linear n i .fst r)) (augmentation-generator n j)
      ∙ BT.0LeftAnnihilates (linear n i .fst r))
    (cong (λ b → BS._·_ b (augmentation n .fst r)) (linear-generator n i j))
  ∙ BS.+IdL (BS._·_ (same n i j) (augmentation n .fst r))
