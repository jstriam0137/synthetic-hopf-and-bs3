{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BooleanReflection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _·_; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (false≢true; true≢false; ⊕-assoc; ⊕-identityʳ)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)

-- A small finite index type used only by the exhaustive evaluator.
data Index : ℕ → Type₀ where
  first : ∀ {n} → Index (suc n)
  next  : ∀ {n} → Index n → Index (suc n)

number : ∀ {n} → Index n → ℕ
number first = 0
number (next i) = suc (number i)

allIndex : (n : ℕ) → (Index n → Bool) → Bool
allIndex zero f = true
allIndex (suc n) f = f first and allIndex n (λ i → f (next i))

sumIndex : (n : ℕ) → (Index n → ℕ) → ℕ
sumIndex zero f = zero
sumIndex (suc n) f = f first + sumIndex n (λ i → f (next i))

and-left : (a b : Bool) → a and b ≡ true → a ≡ true
and-left false b p = rec (false≢true p)
and-left true b p = refl

and-right : (a b : Bool) → a and b ≡ true → b ≡ true
and-right false b p = rec (false≢true p)
and-right true b p = p

allIndex-sound : (n : ℕ) (f : Index n → Bool)
  → allIndex n f ≡ true → (i : Index n) → f i ≡ true
allIndex-sound zero f p ()
allIndex-sound (suc n) f p first =
  and-left (f first) (allIndex n (λ i → f (next i))) p
allIndex-sound (suc n) f p (next i) =
  allIndex-sound n (λ i → f (next i))
    (and-right (f first) (allIndex n (λ i → f (next i))) p) i

boolEq : Bool → Bool → Bool
boolEq false false = true
boolEq true true = true
boolEq _ _ = false

boolEq-sound : (a b : Bool) → boolEq a b ≡ true → a ≡ b
boolEq-sound false false p = refl
boolEq-sound true true p = refl
boolEq-sound false true p = rec (false≢true p)
boolEq-sound true false p = rec (false≢true p)

not-true : (a : Bool) → not a ≡ true → a ≡ false
not-true false p = refl
not-true true p = rec (false≢true p)

lookupBool : ℕ → List Bool → Bool
lookupBool n [] = false
lookupBool zero (x ∷ xs) = x
lookupBool (suc n) (x ∷ xs) = lookupBool n xs

memberNat : ℕ → List ℕ → Bool
memberNat n [] = false
memberNat n (m ∷ ms) = (n ≡ᵇ m) or memberNat n ms

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

odd : ℕ → Bool
odd zero = false
odd (suc zero) = true
odd (suc (suc n)) = odd n

-- The six-bit version is certified against Pascal's recurrence below.
submask : ℕ → ℕ → ℕ → Bool
submask zero a i = i ≡ᵇ 0
submask (suc fuel) a i =
  ((not (odd i)) or odd a) and submask fuel (half a) (half i)

lucas6 : ℕ → ℕ → Bool
lucas6 = submask 6

pascalStep : Bool → List Bool → List Bool
pascalStep previous [] = previous ∷ []
pascalStep previous (x ∷ xs) = (previous ⊕ x) ∷ pascalStep x xs

pascal : ℕ → List Bool
pascal zero = true ∷ []
pascal (suc n) = pascalStep false (pascal n)

-- By definition, this is the binomial coefficient modulo two.
choose₂ : ℕ → ℕ → Bool
choose₂ a i = lookupBool i (pascal a)

lucasEntry : Index 50 → Index 50 → Bool
lucasEntry a i = boolEq (lucas6 (number a) (number i)) (choose₂ (number a) (number i))

lucasRow : Index 50 → Bool
lucasRow a = allIndex 50 (lucasEntry a)

lucasCheck : Bool
lucasCheck = allIndex 50 lucasRow

lucasCheck-passed : lucasCheck ≡ true
lucasCheck-passed = refl

lucas6-correct : (a i : Index 50)
  → lucas6 (number a) (number i) ≡ choose₂ (number a) (number i)
lucas6-correct a i = boolEq-sound _ _
  (allIndex-sound 50 (lucasEntry a)
    (allIndex-sound 50 lucasRow lucasCheck-passed a) i)

parityBelow : ℕ → (ℕ → Bool) → Bool
parityBelow zero f = false
parityBelow (suc n) f = f n ⊕ parityBelow n f

parityList : ∀ {ℓ} {A : Type ℓ} → (A → Bool) → List A → Bool
parityList f [] = false
parityList f (x ∷ xs) = f x ⊕ parityList f xs

parity-append : ∀ {ℓ} {A : Type ℓ} (f : A → Bool) (xs ys : List A)
  → parityList f (xs ++ ys) ≡ parityList f xs ⊕ parityList f ys
parity-append f [] ys = refl
parity-append f (x ∷ xs) ys =
  cong (f x ⊕_) (parity-append f xs ys)
  ∙ ⊕-assoc (f x) (parityList f xs) (parityList f ys)

parity-zero : ∀ {ℓ} {A : Type ℓ} (f : A → Bool)
  → ((a : A) → f a ≡ false) → (xs : List A) → parityList f xs ≡ false
parity-zero f z [] = refl
parity-zero f z (x ∷ xs) =
  cong₂ _⊕_ (z x) (parity-zero f z xs)

-- Every finite F₂ sum of columns annihilated by a functional remains
-- annihilated. Hence it cannot equal a vector on which the functional is 1.
functional-obstruction : ∀ {ℓ} {A : Type ℓ} (columnValue : A → Bool)
  → ((a : A) → columnValue a ≡ false)
  → (xs : List A) → parityList columnValue xs ≡ true → ⊥
functional-obstruction columnValue zeroOnColumns xs equation =
  false≢true (sym (parity-zero columnValue zeroOnColumns xs) ∙ equation)
