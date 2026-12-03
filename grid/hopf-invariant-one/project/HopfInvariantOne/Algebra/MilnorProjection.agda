{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Tactics.CommRingSolver

-- A monomial x^a y^b times a finite list of generators ξ_(h+3).
-- Repetitions in the list encode arbitrary powers of higher generators.
record MilnorMonomial : Type₀ where
  constructor monomial
  field
    xExponent yExponent : ℕ
    higherGenerators : List ℕ
open MilnorMonomial public

multiplyMonomial : MilnorMonomial → MilnorMonomial → MilnorMonomial
multiplyMonomial (monomial a b hs) (monomial c d ks) =
  monomial (a +ℕ c) (b +ℕ d) (hs ++ ks)

data Mixed : MilnorMonomial → Type₀ where
  contains-y : (a b : ℕ) (hs : List ℕ) → Mixed (monomial a (suc b) hs)
  contains-higher : (a b h : ℕ) (hs : List ℕ) → Mixed (monomial a b (h ∷ hs))

twoPower : ℕ → ℕ
twoPower zero = 1
twoPower (suc n) = twoPower n +ℕ twoPower n

module InRing {ℓ} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R)
  open Exponentiation R

  Carrier = fst R

  generatorProjection : Carrier → ℕ → Carrier
  generatorProjection X zero = 1r
  generatorProjection X (suc zero) = X
  generatorProjection X (suc (suc n)) = 0r

  -- The terms indexed i=r,...,r+n in Milnor's coproduct, after
  -- independently killing every ξ_k, k>=2, in both tensor factors.
  coproductTail : Carrier → Carrier → ℕ → ℕ → Carrier
  coproductTail X Y zero r =
    (generatorProjection X zero ^ twoPower r) · generatorProjection Y r
  coproductTail X Y (suc n) r =
    (generatorProjection X (suc n) ^ twoPower r) · generatorProjection Y r
    + coproductTail X Y n (suc r)

  projectedGeneratorCoproduct : Carrier → Carrier → ℕ → Carrier
  projectedGeneratorCoproduct X Y n = coproductTail X Y n 0

  tail-right-higher-zero : (X Y : Carrier) (n r : ℕ)
    → coproductTail X Y n (suc (suc r)) ≡ 0r
  tail-right-higher-zero X Y zero r = 0RightAnnihilates _
  tail-right-higher-zero X Y (suc n) r =
    cong₂ _+_ (0RightAnnihilates _) (tail-right-higher-zero X Y n (suc r))
    ∙ +IdL 0r

  projected-delta-x : (X Y : Carrier)
    → projectedGeneratorCoproduct X Y 1 ≡ X + Y
  projected-delta-x X Y = solve! R

  projected-delta-y : (X Y : Carrier)
    → projectedGeneratorCoproduct X Y 2 ≡ (X ^ 2) · Y
  projected-delta-y X Y = solve! R

  projected-delta-higher : (X Y : Carrier) (n : ℕ)
    → projectedGeneratorCoproduct X Y (suc (suc (suc n))) ≡ 0r
  projected-delta-higher X Y n =
    cong₂ _+_ firstZero
      (cong₂ _+_ secondZero (tail-right-higher-zero X Y (suc n) 0)
       ∙ +IdL 0r)
    ∙ +IdL 0r
    where
    firstZero : (0r · 1r) · 1r ≡ 0r
    firstZero = cong (_· 1r) (0LeftAnnihilates 1r) ∙ 0LeftAnnihilates 1r
    secondZero : (0r · (0r · 1r)) · Y ≡ 0r
    secondZero = cong (_· Y) (0LeftAnnihilates (0r · 1r)) ∙ 0LeftAnnihilates Y

  higherProduct : (ℕ → Carrier) → List ℕ → Carrier
  higherProduct values [] = 1r
  higherProduct values (h ∷ hs) = values (suc (suc (suc h))) · higherProduct values hs

  higherProduct-append : (values : ℕ → Carrier) (hs ks : List ℕ)
    → higherProduct values (hs ++ ks) ≡ higherProduct values hs · higherProduct values ks
  higherProduct-append values [] ks = sym (·IdL _)
  higherProduct-append values (h ∷ hs) ks =
    cong (values (suc (suc (suc h))) ·_) (higherProduct-append values hs ks)
    ∙ ·Assoc _ _ _

  evaluateMonomial : (ℕ → Carrier) → MilnorMonomial → Carrier
  evaluateMonomial values (monomial a b hs) =
    ((values 1 ^ a) · (values 2 ^ b)) · higherProduct values hs

  evaluation-multiplicative : (values : ℕ → Carrier) (m n : MilnorMonomial)
    → evaluateMonomial values (multiplyMonomial m n)
      ≡ evaluateMonomial values m · evaluateMonomial values n
  evaluation-multiplicative values (monomial a b hs) (monomial c d ks) =
    (λ i →
      (sym (·-of-^-is-^-of-+ (values 1) a c) i ·
       sym (·-of-^-is-^-of-+ (values 2) b d) i) ·
       higherProduct-append values hs ks i)
    ∙ rearrange
    where
    rearrange :
      (((values 1 ^ a) · (values 1 ^ c)) · ((values 2 ^ b) · (values 2 ^ d)))
        · (higherProduct values hs · higherProduct values ks)
      ≡ (((values 1 ^ a) · (values 2 ^ b)) · higherProduct values hs)
        · (((values 1 ^ c) · (values 2 ^ d)) · higherProduct values ks)
    rearrange = solve! R

  pureProjection : Carrier → MilnorMonomial → Carrier
  pureProjection X = evaluateMonomial (generatorProjection X)

  deltaProjection : Carrier → Carrier → MilnorMonomial → Carrier
  deltaProjection X Y = evaluateMonomial (projectedGeneratorCoproduct X Y)

  pure-projection-multiplicative : (X : Carrier) (m n : MilnorMonomial)
    → pureProjection X (multiplyMonomial m n) ≡ pureProjection X m · pureProjection X n
  pure-projection-multiplicative X = evaluation-multiplicative (generatorProjection X)

  coproduct-projection-multiplicative : (X Y : Carrier) (m n : MilnorMonomial)
    → deltaProjection X Y (multiplyMonomial m n) ≡ deltaProjection X Y m · deltaProjection X Y n
  coproduct-projection-multiplicative X Y =
    evaluation-multiplicative (projectedGeneratorCoproduct X Y)

  pureProjection-pure : (X : Carrier) (a : ℕ)
    → pureProjection X (monomial a 0 []) ≡ X ^ a
  pureProjection-pure X a = ·IdR _ ∙ ·IdR _

  pureProjection-mixed-zero : (X : Carrier) {m : MilnorMonomial}
    → Mixed m → pureProjection X m ≡ 0r
  pureProjection-mixed-zero X (contains-y a b hs) =
    cong (λ z → ((X ^ a) · z) · higherProduct (generatorProjection X) hs)
      (0LeftAnnihilates (0r ^ b))
    ∙ cong (_· higherProduct (generatorProjection X) hs) (0RightAnnihilates (X ^ a))
    ∙ 0LeftAnnihilates _
  pureProjection-mixed-zero X (contains-higher a b h hs) =
    cong (((X ^ a) · (0r ^ b)) ·_)
      (0LeftAnnihilates (higherProduct (generatorProjection X) hs))
    ∙ 0RightAnnihilates _

  deltaProjection-xy : (X Y : Carrier) (a b : ℕ)
    → deltaProjection X Y (monomial a b [])
      ≡ ((X + Y) ^ a) · (((X ^ 2) · Y) ^ b)
  deltaProjection-xy X Y a b =
    ·IdR _ ∙ cong₂ _·_
      (cong (_^ a) (projected-delta-x X Y))
      (cong (_^ b) (projected-delta-y X Y))

  deltaProjection-pure : (X Y : Carrier) (a : ℕ)
    → deltaProjection X Y (monomial a 0 []) ≡ (X + Y) ^ a
  deltaProjection-pure X Y a = deltaProjection-xy X Y a 0 ∙ ·IdR _

  deltaProjection-shifted-binomial : (X Y : Carrier) (a b : ℕ)
    → deltaProjection X Y (monomial a b [])
      ≡ ((X + Y) ^ a) · ((X ^ (b +ℕ b)) · (Y ^ b))
  deltaProjection-shifted-binomial X Y a b =
    deltaProjection-xy X Y a b
    ∙ cong (((X + Y) ^ a) ·_)
      (^-ldist-· (X ^ 2) Y b
       ∙ cong (_· (Y ^ b))
         (sym (^-rdist-·ℕ X 2 b)
          ∙ cong (X ^_) (cong (b +ℕ_) (Nat.+-zero b))))

  deltaProjection-higher-zero : (X Y : Carrier) (a b h : ℕ) (hs : List ℕ)
    → deltaProjection X Y (monomial a b (h ∷ hs)) ≡ 0r
  deltaProjection-higher-zero X Y a b h hs =
    cong (λ z →
      ((projectedGeneratorCoproduct X Y 1 ^ a) · (projectedGeneratorCoproduct X Y 2 ^ b))
      · (z · higherProduct (projectedGeneratorCoproduct X Y) hs))
      (projected-delta-higher X Y h)
    ∙ cong (((projectedGeneratorCoproduct X Y 1 ^ a) ·
              (projectedGeneratorCoproduct X Y 2 ^ b)) ·_) (0LeftAnnihilates _)
    ∙ 0RightAnnihilates _

  triple : Carrier → Carrier → Carrier → Carrier
  triple a b c = (a · b) · c

  triple-zero₁ : (a b c : Carrier) → a ≡ 0r → triple a b c ≡ 0r
  triple-zero₁ a b c p = cong (λ z → (z · b) · c) p
    ∙ cong (_· c) (0LeftAnnihilates b) ∙ 0LeftAnnihilates c

  triple-zero₂ : (a b c : Carrier) → b ≡ 0r → triple a b c ≡ 0r
  triple-zero₂ a b c p = cong (λ z → (a · z) · c) p
    ∙ cong (_· c) (0RightAnnihilates a) ∙ 0LeftAnnihilates c

  triple-zero₃ : (a b c : Carrier) → c ≡ 0r → triple a b c ≡ 0r
  triple-zero₃ a b c p = cong ((a · b) ·_) p ∙ 0RightAnnihilates (a · b)

  sum-three-zero : (a b c : Carrier) → a ≡ 0r → b ≡ 0r → c ≡ 0r
    → (a + b) + c ≡ 0r
  sum-three-zero a b c p q r = cong₂ _+_ (cong₂ _+_ p q ∙ +IdL 0r) r ∙ +IdL 0r

  -- This is the pure four-factor projection of the unnormalised cobar
  -- insertion differential. Normalisation only removes unit factors,
  -- which are outside the certificate's strictly positive support.
  columnProjection : Carrier → Carrier → Carrier → Carrier
    → MilnorMonomial → MilnorMonomial → MilnorMonomial → Carrier
  columnProjection X₁ X₂ X₃ X₄ m n p =
    (triple (deltaProjection X₁ X₂ m) (pureProjection X₃ n) (pureProjection X₄ p)
     + triple (pureProjection X₁ m) (deltaProjection X₂ X₃ n) (pureProjection X₄ p))
     + triple (pureProjection X₁ m) (pureProjection X₂ n) (deltaProjection X₃ X₄ p)

  two-mixed₁₂ : (X₁ X₂ X₃ X₄ : Carrier) (m n p : MilnorMonomial)
    → Mixed m → Mixed n → columnProjection X₁ X₂ X₃ X₄ m n p ≡ 0r
  two-mixed₁₂ X₁ X₂ X₃ X₄ m n p mixedM mixedN = sum-three-zero _ _ _
    (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₃ mixedN))
    (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ mixedM))
    (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ mixedM))

  two-mixed₁₃ : (X₁ X₂ X₃ X₄ : Carrier) (m n p : MilnorMonomial)
    → Mixed m → Mixed p → columnProjection X₁ X₂ X₃ X₄ m n p ≡ 0r
  two-mixed₁₃ X₁ X₂ X₃ X₄ m n p mixedM mixedP = sum-three-zero _ _ _
    (triple-zero₃ _ _ _ (pureProjection-mixed-zero X₄ mixedP))
    (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ mixedM))
    (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ mixedM))

  two-mixed₂₃ : (X₁ X₂ X₃ X₄ : Carrier) (m n p : MilnorMonomial)
    → Mixed n → Mixed p → columnProjection X₁ X₂ X₃ X₄ m n p ≡ 0r
  two-mixed₂₃ X₁ X₂ X₃ X₄ m n p mixedN mixedP = sum-three-zero _ _ _
    (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₃ mixedN))
    (triple-zero₃ _ _ _ (pureProjection-mixed-zero X₄ mixedP))
    (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₂ mixedN))

  higher-in-first : (X₁ X₂ X₃ X₄ : Carrier) (a b h : ℕ) (hs : List ℕ)
    (n p : MilnorMonomial)
    → columnProjection X₁ X₂ X₃ X₄ (monomial a b (h ∷ hs)) n p ≡ 0r
  higher-in-first X₁ X₂ X₃ X₄ a b h hs n p = sum-three-zero _ _ _
    (triple-zero₁ _ _ _ (deltaProjection-higher-zero X₁ X₂ a b h hs))
    (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ (contains-higher a b h hs)))
    (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ (contains-higher a b h hs)))

  higher-in-second : (X₁ X₂ X₃ X₄ : Carrier) (m : MilnorMonomial)
    (a b h : ℕ) (hs : List ℕ) (p : MilnorMonomial)
    → columnProjection X₁ X₂ X₃ X₄ m (monomial a b (h ∷ hs)) p ≡ 0r
  higher-in-second X₁ X₂ X₃ X₄ m a b h hs p = sum-three-zero _ _ _
    (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₃ (contains-higher a b h hs)))
    (triple-zero₂ _ _ _ (deltaProjection-higher-zero X₂ X₃ a b h hs))
    (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₂ (contains-higher a b h hs)))

  higher-in-third : (X₁ X₂ X₃ X₄ : Carrier) (m n : MilnorMonomial)
    (a b h : ℕ) (hs : List ℕ)
    → columnProjection X₁ X₂ X₃ X₄ m n (monomial a b (h ∷ hs)) ≡ 0r
  higher-in-third X₁ X₂ X₃ X₄ m n a b h hs = sum-three-zero _ _ _
    (triple-zero₃ _ _ _ (pureProjection-mixed-zero X₄ (contains-higher a b h hs)))
    (triple-zero₃ _ _ _ (pureProjection-mixed-zero X₄ (contains-higher a b h hs)))
    (triple-zero₃ _ _ _ (deltaProjection-higher-zero X₃ X₄ a b h hs))

  pureColumnFormula : Carrier → Carrier → Carrier → Carrier → ℕ → ℕ → ℕ → Carrier
  pureColumnFormula X₁ X₂ X₃ X₄ a b c =
    (triple ((X₁ + X₂) ^ a) (X₃ ^ b) (X₄ ^ c)
     + triple (X₁ ^ a) ((X₂ + X₃) ^ b) (X₄ ^ c))
     + triple (X₁ ^ a) (X₂ ^ b) ((X₃ + X₄) ^ c)

  pureColumn-formula : (X₁ X₂ X₃ X₄ : Carrier) (a b c : ℕ)
    → columnProjection X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial b 0 []) (monomial c 0 [])
      ≡ pureColumnFormula X₁ X₂ X₃ X₄ a b c
  pureColumn-formula X₁ X₂ X₃ X₄ a b c i =
    (triple (deltaProjection-pure X₁ X₂ a i)
      (pureProjection-pure X₃ b i) (pureProjection-pure X₄ c i)
     + triple (pureProjection-pure X₁ a i)
        (deltaProjection-pure X₂ X₃ b i) (pureProjection-pure X₄ c i))
     + triple (pureProjection-pure X₁ a i) (pureProjection-pure X₂ b i)
        (deltaProjection-pure X₃ X₄ c i)

  mixedLeftFormula : Carrier → Carrier → Carrier → Carrier → ℕ → ℕ → ℕ → ℕ → Carrier
  mixedLeftFormula X₁ X₂ X₃ X₄ a b c d =
    triple (((X₁ + X₂) ^ a) · (((X₁ ^ 2) · X₂) ^ suc b)) (X₃ ^ c) (X₄ ^ d)

  mixedMiddleFormula : Carrier → Carrier → Carrier → Carrier → ℕ → ℕ → ℕ → ℕ → Carrier
  mixedMiddleFormula X₁ X₂ X₃ X₄ a b c d =
    triple (X₁ ^ c) (((X₂ + X₃) ^ a) · (((X₂ ^ 2) · X₃) ^ suc b)) (X₄ ^ d)

  mixedRightFormula : Carrier → Carrier → Carrier → Carrier → ℕ → ℕ → ℕ → ℕ → Carrier
  mixedRightFormula X₁ X₂ X₃ X₄ a b c d =
    triple (X₁ ^ c) (X₂ ^ d) (((X₃ + X₄) ^ a) · (((X₃ ^ 2) · X₄) ^ suc b))

  mixedLeft-formula : (X₁ X₂ X₃ X₄ : Carrier) (a b c d : ℕ)
    → columnProjection X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial d 0 [])
      ≡ mixedLeftFormula X₁ X₂ X₃ X₄ a b c d
  mixedLeft-formula X₁ X₂ X₃ X₄ a b c d =
    cong₂ _+_
      (cong₂ _+_
        (λ i → triple (deltaProjection-xy X₁ X₂ a (suc b) i)
          (pureProjection-pure X₃ c i) (pureProjection-pure X₄ d i))
        (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ (contains-y a b []))))
      (triple-zero₁ _ _ _ (pureProjection-mixed-zero X₁ (contains-y a b [])))
    ∙ +IdR _ ∙ +IdR _

  mixedMiddle-formula : (X₁ X₂ X₃ X₄ : Carrier) (a b c d : ℕ)
    → columnProjection X₁ X₂ X₃ X₄ (monomial c 0 []) (monomial a (suc b) []) (monomial d 0 [])
      ≡ mixedMiddleFormula X₁ X₂ X₃ X₄ a b c d
  mixedMiddle-formula X₁ X₂ X₃ X₄ a b c d =
    cong₂ _+_
      (cong₂ _+_
        (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₃ (contains-y a b [])))
        (λ i → triple (pureProjection-pure X₁ c i)
          (deltaProjection-xy X₂ X₃ a (suc b) i) (pureProjection-pure X₄ d i)))
      (triple-zero₂ _ _ _ (pureProjection-mixed-zero X₂ (contains-y a b [])))
    ∙ +IdR _ ∙ +IdL _

  mixedRight-formula : (X₁ X₂ X₃ X₄ : Carrier) (a b c d : ℕ)
    → columnProjection X₁ X₂ X₃ X₄ (monomial c 0 []) (monomial d 0 []) (monomial a (suc b) [])
      ≡ mixedRightFormula X₁ X₂ X₃ X₄ a b c d
  mixedRight-formula X₁ X₂ X₃ X₄ a b c d =
    cong₂ _+_
      (cong₂ _+_
        (triple-zero₃ _ _ _ (pureProjection-mixed-zero X₄ (contains-y a b [])))
        (triple-zero₃ _ _ _ (pureProjection-mixed-zero X₄ (contains-y a b []))))
      (λ i → triple (pureProjection-pure X₁ c i) (pureProjection-pure X₂ d i)
        (deltaProjection-xy X₃ X₄ a (suc b) i))
    ∙ cong (_+ mixedRightFormula X₁ X₂ X₃ X₄ a b c d) (+IdL 0r)
    ∙ +IdL _

  reducedColumn : Carrier → Carrier → Carrier → Carrier
    → MilnorMonomial → MilnorMonomial → MilnorMonomial → Carrier
  reducedColumn X₁ X₂ X₃ X₄ (monomial a b (h ∷ hs)) n p = 0r
  reducedColumn X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d (h ∷ hs)) p = 0r
  reducedColumn X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d []) (monomial e f (h ∷ hs)) = 0r
  reducedColumn X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c 0 []) (monomial e 0 []) =
    pureColumnFormula X₁ X₂ X₃ X₄ a c e
  reducedColumn X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e 0 []) =
    mixedLeftFormula X₁ X₂ X₃ X₄ a b c e
  reducedColumn X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e 0 []) =
    mixedMiddleFormula X₁ X₂ X₃ X₄ c d a e
  reducedColumn X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c 0 []) (monomial e (suc f) []) =
    mixedRightFormula X₁ X₂ X₃ X₄ e f a c
  reducedColumn X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c (suc d) []) (monomial e f []) = 0r
  reducedColumn X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e (suc f) []) = 0r
  reducedColumn X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e (suc f) []) = 0r

  column-reduction : (X₁ X₂ X₃ X₄ : Carrier) (m n p : MilnorMonomial)
    → columnProjection X₁ X₂ X₃ X₄ m n p ≡ reducedColumn X₁ X₂ X₃ X₄ m n p
  column-reduction X₁ X₂ X₃ X₄ (monomial a b (h ∷ hs)) n p = higher-in-first X₁ X₂ X₃ X₄ a b h hs n p
  column-reduction X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d (h ∷ hs)) p = higher-in-second X₁ X₂ X₃ X₄ (monomial a b []) c d h hs p
  column-reduction X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d []) (monomial e f (h ∷ hs)) = higher-in-third X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d []) e f h hs
  column-reduction X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c 0 []) (monomial e 0 []) = pureColumn-formula X₁ X₂ X₃ X₄ a c e
  column-reduction X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e 0 []) = mixedLeft-formula X₁ X₂ X₃ X₄ a b c e
  column-reduction X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e 0 []) = mixedMiddle-formula X₁ X₂ X₃ X₄ c d a e
  column-reduction X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c 0 []) (monomial e (suc f) []) = mixedRight-formula X₁ X₂ X₃ X₄ e f a c
  column-reduction X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c (suc d) []) (monomial e f []) =
    two-mixed₁₂ X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c (suc d) []) (monomial e f [])
      (contains-y a b []) (contains-y c d [])
  column-reduction X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e (suc f) []) =
    two-mixed₁₃ X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e (suc f) [])
      (contains-y a b []) (contains-y e f [])
  column-reduction X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e (suc f) []) =
    two-mixed₂₃ X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e (suc f) [])
      (contains-y c d []) (contains-y e f [])
