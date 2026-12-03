{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Vectors where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _∸_; _·_; _<ᵇ_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (isSetBool; false≢true; ⊕-identityʳ)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
import Cubical.HITs.SetQuotients.Base as Q
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Support
open import HopfInvariantOne.Algebra.Cobar49Check
open import HopfInvariantOne.Algebra.Cobar49Enumeration

record Word4 : Type₀ where
  constructor word
  field
    exponent₁ exponent₂ exponent₃ exponent₄ : ℕ

functional : Word4 → Bool
functional (word a b c d) = support a b c d

selected : ∀ {ℓ} {A : Type ℓ} → Bool → A → List A
selected false a = []
selected true a = a ∷ []

selected-evaluation : ∀ {ℓ} {A : Type ℓ} (f : A → Bool) (keep : Bool) (a : A)
  → parityList f (selected keep a) ≡ keep and f a
selected-evaluation f false a = refl
selected-evaluation f true a = ⊕-identityʳ (f a)

selectBelow : ∀ {ℓ} {A : Type ℓ} → ℕ → (ℕ → Bool) → (ℕ → A) → List A
selectBelow 0 keep term = []
selectBelow (suc n) keep term = selected (keep n) (term n) ++ selectBelow n keep term

selectBelow-evaluation : ∀ {ℓ} {A : Type ℓ} (f : A → Bool)
  (n : ℕ) (keep : ℕ → Bool) (term : ℕ → A)
  → parityList f (selectBelow n keep term)
    ≡ parityBelow n (λ i → keep i and f (term i))
selectBelow-evaluation f 0 keep term = refl
selectBelow-evaluation f (suc n) keep term =
  parity-append f (selected (keep n) (term n)) (selectBelow n keep term)
  ∙ cong₂ _⊕_ (selected-evaluation f (keep n) (term n))
      (selectBelow-evaluation f n keep term)

splitTerms : (ℕ → ℕ → Word4) → ℕ → ℕ → List Word4
splitTerms term a b = selectBelow (suc a)
  (λ i → lucas6 a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
  (λ i → term (i + 2 · b) ((a ∸ i) + b))

splitTerms-evaluation : (term : ℕ → ℕ → Word4) (a b : ℕ)
  → parityList functional (splitTerms term a b)
    ≡ splitValue (λ l r → functional (term l r)) a b
splitTerms-evaluation term a b = selectBelow-evaluation functional (suc a)
  (λ i → lucas6 a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
  (λ i → term (i + 2 · b) ((a ∸ i) + b))

pureTerms : ℕ → ℕ → ℕ → List Word4
pureTerms a b c =
  (splitTerms (λ l r → word l r b c) a 0 ++
   splitTerms (λ l r → word a l r c) b 0) ++
   splitTerms (λ l r → word a b l r) c 0

pureTerms-evaluation : (a b c : ℕ)
  → parityList functional (pureTerms a b c) ≡ pureValue a b c
pureTerms-evaluation a b c =
  parity-append functional (u ++ v) w
  ∙ cong₂ _⊕_
      (parity-append functional u v
        ∙ cong₂ _⊕_ (splitTerms-evaluation (λ l r → word l r b c) a 0)
                    (splitTerms-evaluation (λ l r → word a l r c) b 0))
      (splitTerms-evaluation (λ l r → word a b l r) c 0)
  where
  u = splitTerms (λ l r → word l r b c) a 0
  v = splitTerms (λ l r → word a l r c) b 0
  w = splitTerms (λ l r → word a b l r) c 0

mixedTerms : Position → ℕ → ℕ → ℕ → ℕ → List Word4
mixedTerms left   a b c d = splitTerms (λ l r → word l r c d) a b
mixedTerms middle a b c d = splitTerms (λ l r → word c l r d) a b
mixedTerms right  a b c d = splitTerms (λ l r → word c d l r) a b

mixedTerms-evaluation : (pos : Position) (a b c d : ℕ)
  → parityList functional (mixedTerms pos a b c d) ≡ mixedValue pos a b c d
mixedTerms-evaluation left   a b c d = splitTerms-evaluation (λ l r → word l r c d) a b
mixedTerms-evaluation middle a b c d = splitTerms-evaluation (λ l r → word c l r d) a b
mixedTerms-evaluation right  a b c d = splitTerms-evaluation (λ l r → word c d l r) a b

columnTerms : RelevantColumn → List Word4
columnTerms (pure a b c total) = pureTerms (suc a) (suc b) (suc c)
columnTerms (mixed pos a b c d total) = mixedTerms pos a (suc b) (suc c) (suc d)

columnTerms-annihilated : (column : RelevantColumn)
  → parityList functional (columnTerms column) ≡ false
columnTerms-annihilated (pure a b c total) =
  pureTerms-evaluation (suc a) (suc b) (suc c)
  ∙ pure-all-positive-triples a b c total
columnTerms-annihilated (mixed pos a b c d total) =
  mixedTerms-evaluation pos a (suc b) (suc c) (suc d)
  ∙ mixed-all-degree49-descriptions pos a b c d total

sumColumns : List RelevantColumn → List Word4
sumColumns [] = []
sumColumns (column ∷ columns) = columnTerms column ++ sumColumns columns

sumColumns-annihilated : (columns : List RelevantColumn)
  → parityList functional (sumColumns columns) ≡ false
sumColumns-annihilated [] = refl
sumColumns-annihilated (column ∷ columns) =
  parity-append functional (columnTerms column) (sumColumns columns)
  ∙ cong₂ _⊕_ (columnTerms-annihilated column) (sumColumns-annihilated columns)

-- Quotient finite formal F₂ sums by equality under all F₂ linear
-- functionals. This presentation makes the separating functional explicit.
-- No claim identifying this quotient with Steenrod Ext is made here.
ParityEqual : ∀ {ℓ} {A : Type ℓ} → List A → List A → Type ℓ
ParityEqual {A = A} xs ys = (f : A → Bool) → parityList f xs ≡ parityList f ys

Vector : ∀ {ℓ} → Type ℓ → Type ℓ
Vector A = Q._/_ (List A) ParityEqual

evaluateVector : ∀ {ℓ} {A : Type ℓ} → (A → Bool) → Vector A → Bool
evaluateVector f Q.[ xs ] = parityList f xs
evaluateVector f (Q.eq/ xs ys equality i) = equality f i
evaluateVector f (Q.squash/ x y p q i j) =
  isSetBool (evaluateVector f x) (evaluateVector f y)
    (cong (evaluateVector f) p) (cong (evaluateVector f) q) i j

target : Vector Word4
target = Q.[ word 1 16 16 16 ∷ [] ]

boundarySum : List RelevantColumn → Vector Word4
boundarySum columns = Q.[ sumColumns columns ]

target-not-boundary-sum : (columns : List RelevantColumn) → boundarySum columns ≡ target → ⊥
target-not-boundary-sum columns equality = false≢true
  (sym (sumColumns-annihilated columns)
   ∙ cong (evaluateVector functional) equality)
