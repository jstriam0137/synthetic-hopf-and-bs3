{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorConvolution where

-- Uniform associativity of the Frobenius-twisted convolution underlying
-- Milnor's coproduct. All sums are finite in each coordinate. This is
-- proved in an arbitrary characteristic-two commutative ring.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Tactics.CommRingSolver
import HopfInvariantOne.Algebra.CubicFrobenius as CF

module Construction {ℓ} (R : CommRing ℓ)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r) where
  open CommRingStr (R .snd)
  module F = CF.CharacteristicTwo R two-zero
  Carrier = R .fst

  -- The ordered n+1 terms have coordinates (n,0),(n-1,1),...,(0,n).
  diagonal : ℕ → (ℕ → ℕ → Carrier) → Carrier
  diagonal zero f = f 0 0
  diagonal (suc n) f = f (suc n) 0 + diagonal n (λ i j → f i (suc j))

  diagonal-cong : (n : ℕ) (f g : ℕ → ℕ → Carrier)
    → ((i j : ℕ) → f i j ≡ g i j) → diagonal n f ≡ diagonal n g
  diagonal-cong zero f g pointwise = pointwise 0 0
  diagonal-cong (suc n) f g pointwise =
    cong₂ _+_ (pointwise (suc n) 0)
      (diagonal-cong n (λ i j → f i (suc j)) (λ i j → g i (suc j))
        (λ i j → pointwise i (suc j)))

  diagonal-cong-total : (n : ℕ) (f g : ℕ → ℕ → Carrier)
    → ((i j : ℕ) → i +ℕ j ≡ n → f i j ≡ g i j)
    → diagonal n f ≡ diagonal n g
  diagonal-cong-total zero f g pointwise = pointwise 0 0 refl
  diagonal-cong-total (suc n) f g pointwise =
    cong₂ _+_ (pointwise (suc n) 0 (Nat.+-zero (suc n)))
      (diagonal-cong-total n (λ i j → f i (suc j)) (λ i j → g i (suc j))
        (λ i j total → pointwise i (suc j) (Nat.+-suc i j ∙ cong suc total)))

  private
    interchange : (a b c d : Carrier)
      → (a + b) + (c + d) ≡ (a + c) + (b + d)
    interchange a b c d = solve! R

  diagonal-add : (n : ℕ) (f g : ℕ → ℕ → Carrier)
    → diagonal n (λ i j → f i j + g i j) ≡ diagonal n f + diagonal n g
  diagonal-add zero f g = refl
  diagonal-add (suc n) f g =
    cong ((f (suc n) 0 + g (suc n) 0) +_)
      (diagonal-add n (λ i j → f i (suc j)) (λ i j → g i (suc j)))
    ∙ interchange (f (suc n) 0) (g (suc n) 0)
        (diagonal n (λ i j → f i (suc j)))
        (diagonal n (λ i j → g i (suc j)))

  diagonal-mul-left : (a : Carrier) (n : ℕ) (f : ℕ → ℕ → Carrier)
    → a · diagonal n f ≡ diagonal n (λ i j → a · f i j)
  diagonal-mul-left a zero f = refl
  diagonal-mul-left a (suc n) f =
    ·DistR+ a (f (suc n) 0) (diagonal n (λ i j → f i (suc j)))
    ∙ cong ((a · f (suc n) 0) +_)
        (diagonal-mul-left a n (λ i j → f i (suc j)))

  diagonal-mul-right : (a : Carrier) (n : ℕ) (f : ℕ → ℕ → Carrier)
    → diagonal n f · a ≡ diagonal n (λ i j → f i j · a)
  diagonal-mul-right a zero f = refl
  diagonal-mul-right a (suc n) f =
    ·DistL+ (f (suc n) 0) (diagonal n (λ i j → f i (suc j))) a
    ∙ cong ((f (suc n) 0 · a) +_)
        (diagonal-mul-right a n (λ i j → f i (suc j)))

  diagonal-frobenius : (k n : ℕ) (f : ℕ → ℕ → Carrier)
    → F.frobenius k (diagonal n f)
      ≡ diagonal n (λ i j → F.frobenius k (f i j))
  diagonal-frobenius k zero f = refl
  diagonal-frobenius k (suc n) f =
    F.frobenius-additive k (f (suc n) 0) (diagonal n (λ i j → f i (suc j)))
    ∙ cong (F.frobenius k (f (suc n) 0) +_)
        (diagonal-frobenius k n (λ i j → f i (suc j)))

  frobenius-compose : (k j : ℕ) (x : Carrier)
    → F.frobenius k (F.frobenius j x) ≡ F.frobenius (k +ℕ j) x
  frobenius-compose zero j x = refl
  frobenius-compose (suc k) j x =
    cong₂ _·_ (frobenius-compose k j x) (frobenius-compose k j x)

  -- Reassociate the finite triangular index set (i+j)+k=n into i+(j+k)=n.
  triangular-reassociation : (n : ℕ) (f : ℕ → ℕ → ℕ → Carrier)
    → diagonal n (λ j k → diagonal j (λ i h → f i h k))
      ≡ diagonal n (λ i h → diagonal h (λ j k → f i j k))
  triangular-reassociation zero f = refl
  triangular-reassociation (suc n) f =
    sym (+Assoc (f (suc n) 0 0)
      (diagonal n (λ i h → f i (suc h) 0))
      (diagonal n (λ j k → diagonal j (λ i h → f i h (suc k)))))
    ∙ cong (λ z → f (suc n) 0 0 +
           (diagonal n (λ i h → f i (suc h) 0) + z))
        (triangular-reassociation n (λ i j k → f i j (suc k)))
    ∙ cong (f (suc n) 0 0 +_)
        (sym (diagonal-add n (λ i h → f i (suc h) 0)
          (λ i h → diagonal h (λ j k → f i j (suc k)))))

  convolution : (ℕ → Carrier) → (ℕ → Carrier) → ℕ → Carrier
  convolution a b n = diagonal n (λ i j → F.frobenius j (a i) · b j)

  private
    tripleTerm : (a b c : ℕ → Carrier) → ℕ → ℕ → ℕ → Carrier
    tripleTerm a b c i j k =
      (F.frobenius (j +ℕ k) (a i) · F.frobenius k (b j)) · c k

    left-expansion : (a b c : ℕ → Carrier) (n : ℕ)
      → convolution (convolution a b) c n
        ≡ diagonal n (λ j k → diagonal j (λ i h → tripleTerm a b c i h k))
    left-expansion a b c n = diagonal-cong n
      (λ j k → F.frobenius k (diagonal j (λ i h → F.frobenius h (a i) · b h)) · c k)
      (λ j k → diagonal j (λ i h → tripleTerm a b c i h k))
      (λ j k →
        cong (_· c k) (diagonal-frobenius k j (λ i h → F.frobenius h (a i) · b h))
        ∙ diagonal-mul-right (c k) j (λ i h → F.frobenius k (F.frobenius h (a i) · b h))
        ∙ diagonal-cong j
          (λ i h → F.frobenius k (F.frobenius h (a i) · b h) · c k)
          (λ i h → tripleTerm a b c i h k)
          (λ i h → cong (_· c k)
            (F.frobenius-multiplicative k (F.frobenius h (a i)) (b h)
             ∙ cong (_· F.frobenius k (b h))
               (frobenius-compose k h (a i)
                ∙ cong (λ e → F.frobenius e (a i)) (Nat.+-comm k h)))))

    right-expansion : (a b c : ℕ → Carrier) (n : ℕ)
      → convolution a (convolution b c) n
        ≡ diagonal n (λ i h → diagonal h (λ j k → tripleTerm a b c i j k))
    right-expansion a b c n = diagonal-cong n
      (λ i h → F.frobenius h (a i) · diagonal h (λ j k → F.frobenius k (b j) · c k))
      (λ i h → diagonal h (λ j k → tripleTerm a b c i j k))
      (λ i h → diagonal-mul-left (F.frobenius h (a i)) h
          (λ j k → F.frobenius k (b j) · c k)
        ∙ diagonal-cong-total h
          (λ j k → F.frobenius h (a i) · (F.frobenius k (b j) · c k))
          (λ j k → tripleTerm a b c i j k)
          (λ j k total →
            cong (λ e → F.frobenius e (a i) · (F.frobenius k (b j) · c k)) (sym total)
            ∙ ·Assoc (F.frobenius (j +ℕ k) (a i)) (F.frobenius k (b j)) (c k)))

  convolution-associative : (a b c : ℕ → Carrier) (n : ℕ)
    → convolution (convolution a b) c n ≡ convolution a (convolution b c) n
  convolution-associative a b c n = left-expansion a b c n
    ∙ triangular-reassociation n (tripleTerm a b c)
    ∙ sym (right-expansion a b c n)

  -- The sequence (1,0,0,...) is the two-sided convolution unit.
  unitSequence : ℕ → Carrier
  unitSequence zero = 1r
  unitSequence (suc n) = 0r

  private
    module RT = RingTheory (CommRing→Ring R)

  diagonal-zero : (n : ℕ) → diagonal n (λ _ _ → 0r) ≡ 0r
  diagonal-zero zero = refl
  diagonal-zero (suc n) = cong (0r +_) (diagonal-zero n) ∙ +IdL 0r

  frobenius-unit-sequence : (k n : ℕ) → F.frobenius k (unitSequence n) ≡ unitSequence n
  frobenius-unit-sequence k zero = F.frobenius-one k
  frobenius-unit-sequence k (suc n) = IsCommRingHom.pres0 (F.frobeniusHom k .snd)

  diagonal-last : (a : ℕ → Carrier) (n : ℕ)
    → diagonal n (λ i j → unitSequence i · a j) ≡ a n
  diagonal-last a zero = ·IdL (a 0)
  diagonal-last a (suc n) = cong₂ _+_ (RT.0LeftAnnihilates (a 0))
    (diagonal-last (λ i → a (suc i)) n) ∙ +IdL (a (suc n))

  convolution-unit-left : (a : ℕ → Carrier) (n : ℕ)
    → convolution unitSequence a n ≡ a n
  convolution-unit-left a n = diagonal-cong n
    (λ i j → F.frobenius j (unitSequence i) · a j)
    (λ i j → unitSequence i · a j)
    (λ i j → cong (_· a j) (frobenius-unit-sequence j i))
    ∙ diagonal-last a n

  convolution-unit-right : (a : ℕ → Carrier) (n : ℕ)
    → convolution a unitSequence n ≡ a n
  convolution-unit-right a zero = ·IdR (a 0)
  convolution-unit-right a (suc n) = cong₂ _+_ (·IdR (a (suc n)))
    (diagonal-cong n (λ i j → F.frobenius (suc j) (a i) · 0r)
      (λ _ _ → 0r) (λ i j → RT.0RightAnnihilates (F.frobenius (suc j) (a i)))
      ∙ diagonal-zero n)
    ∙ +IdR (a (suc n))

-- Every coefficient homomorphism commutes with the finite convolution.
-- In the polynomial coalgebra this permits substitution of complete
-- coproducts before applying the associativity theorem above.
module Morphism {ℓ ℓ′} (R : CommRing ℓ) (S : CommRing ℓ′)
  (charR : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (charS : let open CommRingStr (S .snd) in 1r + 1r ≡ 0r)
  (f : CommRingHom R S) where
  private
    module A = Construction R charR
    module B = Construction S charS
    module Sg = CommRingStr (S .snd)
    module fh = IsCommRingHom (f .snd)
    module Fh = CF.HomPowers f

  diagonal-image : (n : ℕ) (g : ℕ → ℕ → R .fst)
    → f .fst (A.diagonal n g) ≡ B.diagonal n (λ i j → f .fst (g i j))
  diagonal-image zero g = refl
  diagonal-image (suc n) g =
    fh.pres+ (g (suc n) 0) (A.diagonal n (λ i j → g i (suc j)))
    ∙ cong (Sg._+_ (f .fst (g (suc n) 0)))
        (diagonal-image n (λ i j → g i (suc j)))

  convolution-image : (a b : ℕ → R .fst) (n : ℕ)
    → f .fst (A.convolution a b n)
      ≡ B.convolution (λ i → f .fst (a i)) (λ j → f .fst (b j)) n
  convolution-image a b n =
    diagonal-image n (λ i j → CommRingStr._·_ (R .snd) (A.F.frobenius j (a i)) (b j))
    ∙ B.diagonal-cong n
        (λ i j → f .fst (CommRingStr._·_ (R .snd) (A.F.frobenius j (a i)) (b j)))
        (λ i j → Sg._·_ (B.F.frobenius j (f .fst (a i))) (f .fst (b j)))
        (λ i j → fh.pres· (A.F.frobenius j (a i)) (b j)
          ∙ cong (λ z → Sg._·_ z (f .fst (b j))) (Fh.preserves-frobenius j (a i)))
