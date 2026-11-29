{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.FreeCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

private
  variable
    ℓ ℓP : Level

module _ {X : Type ℓ} {a b c : X} where
  -- The edge and the entire chamber square form the cancellable pair.
  -- A chamber square by itself need not have a contractible type.
  LongPair : (p : a ≡ b) (q : b ≡ c) → Type ℓ
  LongPair p q = Σ[ r ∈ (a ≡ c) ] Square p r refl q

  long-pair-contractible : (p : a ≡ b) (q : b ≡ c) → isContr (LongPair p q)
  long-pair-contractible p q = isContrSinglP (λ i → a ≡ q i) p

  FirstPair : (q : b ≡ c) (r : a ≡ c) → Type ℓ
  FirstPair q r = Σ[ p ∈ (a ≡ b) ] Square p r refl q

  first-pair-contractible : (q : b ≡ c) (r : a ≡ c) → isContr (FirstPair q r)
  first-pair-contractible q r =
    isOfHLevelRetractFromIso 0 reverse-Iso (isContrSinglP (λ i → a ≡ q (~ i)) r)
    where
    reverse-Iso : Iso (FirstPair q r) (singlP (λ i → a ≡ q (~ i)) r)
    Iso.fun reverse-Iso (p , square) = p , (λ i → square (~ i))
    Iso.inv reverse-Iso (p , square) = p , (λ i → square (~ i))
    Iso.sec reverse-Iso _ = refl
    Iso.ret reverse-Iso _ = refl

  LastPair : (p : a ≡ b) (r : a ≡ c) → Type ℓ
  LastPair p r = Σ[ q ∈ (b ≡ c) ] Square p r refl q

  last-pair-contractible : (p : a ≡ b) (r : a ≡ c) → isContr (LastPair p r)
  last-pair-contractible p r =
    isOfHLevelRetractFromIso 0 transpose-Iso (isContrSinglP (λ i → p i ≡ r i) refl)
    where
    transpose-Iso : Iso (LastPair p r) (singlP (λ i → p i ≡ r i) refl)
    Iso.fun transpose-Iso (q , square) = q , (λ i j → square j i)
    Iso.inv transpose-Iso (q , square) = q , (λ i j → square j i)
    Iso.sec transpose-Iso _ = refl
    Iso.ret transpose-Iso _ = refl

  -- Type-valued dependent data on all remaining cells can be retained while
  -- eliminating a free edge/chamber pair. This supplies the local operation
  -- needed by a disk-collapse certificate; it does not assume the certificate.
  erase-long-pair : (p : a ≡ b) (q : b ≡ c) (P : LongPair p q → Type ℓP)
    → ((z : LongPair p q) → P z) ≃ P (fst (long-pair-contractible p q))
  erase-long-pair p q P = Π-contractDom (long-pair-contractible p q)

  erase-first-pair : (q : b ≡ c) (r : a ≡ c) (P : FirstPair q r → Type ℓP)
    → ((z : FirstPair q r) → P z) ≃ P (fst (first-pair-contractible q r))
  erase-first-pair q r P = Π-contractDom (first-pair-contractible q r)

  erase-last-pair : (p : a ≡ b) (r : a ≡ c) (P : LastPair p r → Type ℓP)
    → ((z : LastPair p r) → P z) ≃ P (fst (last-pair-contractible p r))
  erase-last-pair p r P = Π-contractDom (last-pair-contractible p r)
