{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayBinaryWeight where

-- The binary-carry estimate used by the May filtration. Popcount is
-- defined through the pinned, proved equivalence BinNat ≃ Nat; binary
-- addition below has an explicit numerical correctness proof.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; doubleℕ; doublesℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-refl; ≤-reflexive; ≤-suc; suc-≤-suc; ≤-trans)
import Cubical.Data.BinNat.BinNat as B
open B using (Binℕ; Pos; binℕ0; binℕpos; x0; x1)
import HopfInvariantOne.Algebra.CubicFrobenius as CF

mutual
  count : Binℕ → ℕ
  count binℕ0 = zero
  count (binℕpos p) = countPos p

  countPos : Pos → ℕ
  countPos (x0 p) = countPos p
  countPos (x1 b) = suc (count b)

mutual
  addBin : Binℕ → Binℕ → Binℕ
  addBin binℕ0 b = b
  addBin (binℕpos p) binℕ0 = binℕpos p
  addBin (binℕpos p) (binℕpos q) = binℕpos (addPos p q)

  addPos : Pos → Pos → Pos
  addPos (x0 p) (x0 q) = x0 (addPos p q)
  addPos (x0 p) (x1 b) = x1 (addBin (binℕpos p) b)
  addPos (x1 a) (x0 q) = x1 (addBin a (binℕpos q))
  addPos (x1 a) (x1 b) = x0 (B.Binℕ⇒Pos (addBin a b))

double-add : (m n : ℕ) → doubleℕ (m + n) ≡ doubleℕ m + doubleℕ n
double-add zero n = refl
double-add (suc m) n = cong (λ z → suc (suc z)) (double-add m n)

double-as-add : (n : ℕ) → doubleℕ n ≡ n + n
double-as-add zero = refl
double-as-add (suc n) = cong (λ z → suc (suc z)) (double-as-add n)
  ∙ sym (cong suc (Nat.+-suc n n))

mutual
  addBin-value : (a b : Binℕ) → B.Binℕ→ℕ (addBin a b) ≡ B.Binℕ→ℕ a + B.Binℕ→ℕ b
  addBin-value binℕ0 b = refl
  addBin-value (binℕpos p) binℕ0 = sym (Nat.+-zero (B.Pos→ℕ p))
  addBin-value (binℕpos p) (binℕpos q) = addPos-value p q

  addPos-value : (p q : Pos) → B.Pos→ℕ (addPos p q) ≡ B.Pos→ℕ p + B.Pos→ℕ q
  addPos-value (x0 p) (x0 q) = cong doubleℕ (addPos-value p q)
    ∙ double-add (B.Pos→ℕ p) (B.Pos→ℕ q)
  addPos-value (x0 p) (x1 b) = cong (λ z → suc (doubleℕ z)) (addBin-value (binℕpos p) b)
    ∙ cong suc (double-add (B.Pos→ℕ p) (B.Binℕ→ℕ b))
    ∙ sym (Nat.+-suc (doubleℕ (B.Pos→ℕ p)) (doubleℕ (B.Binℕ→ℕ b)))
  addPos-value (x1 a) (x0 q) = cong (λ z → suc (doubleℕ z)) (addBin-value a (binℕpos q))
    ∙ cong suc (double-add (B.Binℕ→ℕ a) (B.Pos→ℕ q))
  addPos-value (x1 a) (x1 b) = cong (λ z → suc (suc (doubleℕ z)))
      (B.Binℕ⇒Pos⇒ℕ (addBin a b) ∙ addBin-value a b)
    ∙ cong (λ z → suc (suc z)) (double-add (B.Binℕ→ℕ a) (B.Binℕ→ℕ b))
    ∙ sym (cong suc (Nat.+-suc (doubleℕ (B.Binℕ→ℕ a)) (doubleℕ (B.Binℕ→ℕ b))))

mutual
  next-count : (b : Binℕ) → countPos (B.Binℕ⇒Pos b) ≤ suc (count b)
  next-count binℕ0 = ≤-refl
  next-count (binℕpos p) = successor-count p

  successor-count : (p : Pos) → countPos (B.sucPos p) ≤ suc (countPos p)
  successor-count (x0 p) = ≤-refl
  successor-count (x1 b) = ≤-suc (next-count b)

mutual
  addBin-count : (a b : Binℕ) → count (addBin a b) ≤ count a + count b
  addBin-count binℕ0 b = ≤-refl
  addBin-count (binℕpos p) binℕ0 = ≤-reflexive (sym (Nat.+-zero (countPos p)))
  addBin-count (binℕpos p) (binℕpos q) = addPos-count p q

  addPos-count : (p q : Pos) → countPos (addPos p q) ≤ countPos p + countPos q
  addPos-count (x0 p) (x0 q) = addPos-count p q
  addPos-count (x0 p) (x1 b) = subst (countPos (addPos (x0 p) (x1 b)) ≤_)
    (sym (Nat.+-suc (countPos p) (count b))) (suc-≤-suc (addBin-count (binℕpos p) b))
  addPos-count (x1 a) (x0 q) = suc-≤-suc (addBin-count a (binℕpos q))
  addPos-count (x1 a) (x1 b) = subst (countPos (addPos (x1 a) (x1 b)) ≤_)
    (sym (cong suc (Nat.+-suc (count a) (count b))))
    (≤-suc (≤-trans (next-count (addBin a b)) (suc-≤-suc (addBin-count a b))))

popcount : ℕ → ℕ
popcount n = count (B.ℕ→Binℕ n)

encoding-add : (m n : ℕ) → B.ℕ→Binℕ (m + n) ≡ addBin (B.ℕ→Binℕ m) (B.ℕ→Binℕ n)
encoding-add m n = cong B.ℕ→Binℕ
    (sym (addBin-value (B.ℕ→Binℕ m) (B.ℕ→Binℕ n)
      ∙ cong₂ _+_ (B.ℕ→Binℕ→ℕ m) (B.ℕ→Binℕ→ℕ n)))
  ∙ B.Binℕ→ℕ→Binℕ (addBin (B.ℕ→Binℕ m) (B.ℕ→Binℕ n))

popcount-subadditive : (m n : ℕ) → popcount (m + n) ≤ popcount m + popcount n
popcount-subadditive m n = subst (_≤ popcount m + popcount n)
  (sym (cong count (encoding-add m n))) (addBin-count (B.ℕ→Binℕ m) (B.ℕ→Binℕ n))

countPos-positive : (p : Pos) → 1 ≤ countPos p
countPos-positive (x0 p) = countPos-positive p
countPos-positive (x1 b) = suc-≤-suc zero-≤

popcount-positive : (n : ℕ) → 1 ≤ popcount (suc n)
popcount-positive n = countPos-positive (B.ℕ⇒Pos n)

popcount-zero : popcount zero ≡ zero
popcount-zero = refl

doubleBin : Binℕ → Binℕ
doubleBin binℕ0 = binℕ0
doubleBin (binℕpos p) = binℕpos (x0 p)

doubleBin-value : (b : Binℕ) → B.Binℕ→ℕ (doubleBin b) ≡ doubleℕ (B.Binℕ→ℕ b)
doubleBin-value binℕ0 = refl
doubleBin-value (binℕpos p) = refl

doubleBin-count : (b : Binℕ) → count (doubleBin b) ≡ count b
doubleBin-count binℕ0 = refl
doubleBin-count (binℕpos p) = refl

popcount-decoding : (b : Binℕ) → popcount (B.Binℕ→ℕ b) ≡ count b
popcount-decoding b = cong count (B.Binℕ→ℕ→Binℕ b)

popcount-double : (n : ℕ) → popcount (doubleℕ n) ≡ popcount n
popcount-double n = cong popcount
    (sym (doubleBin-value (B.ℕ→Binℕ n) ∙ cong doubleℕ (B.ℕ→Binℕ→ℕ n)))
  ∙ popcount-decoding (doubleBin (B.ℕ→Binℕ n)) ∙ doubleBin-count (B.ℕ→Binℕ n)

popcount-doubled-sum : (n : ℕ) → popcount (n + n) ≡ popcount n
popcount-doubled-sum n = cong popcount (sym (double-as-add n)) ∙ popcount-double n

popcount-shift : (k n : ℕ) → popcount (doublesℕ k n) ≡ popcount n
popcount-shift zero n = refl
popcount-shift (suc k) n = popcount-shift k (doubleℕ n) ∙ popcount-double n

popcount-twoPower : (n : ℕ) → popcount (CF.twoPower n) ≡ 1
popcount-twoPower zero = refl
popcount-twoPower (suc n) = popcount-doubled-sum (CF.twoPower n) ∙ popcount-twoPower n

popcount-twoPower-times : (k n : ℕ) → popcount (CF.twoPower k · n) ≡ popcount n
popcount-twoPower-times zero n = cong popcount (Nat.·-identityˡ n)
popcount-twoPower-times (suc k) n =
  cong popcount (sym (Nat.·-distribʳ (CF.twoPower k) (CF.twoPower k) n))
  ∙ popcount-doubled-sum (CF.twoPower k · n) ∙ popcount-twoPower-times k n

popcount-times-twoPower : (n k : ℕ) → popcount (n · CF.twoPower k) ≡ popcount n
popcount-times-twoPower n k = cong popcount (Nat.·-comm n (CF.twoPower k))
  ∙ popcount-twoPower-times k n
