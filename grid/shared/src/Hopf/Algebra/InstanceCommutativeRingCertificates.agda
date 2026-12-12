{-# OPTIONS --safe --cubical #-}
-- Small structural additive certificates, without reflected polynomial goals.
module Hopf.Algebra.InstanceCommutativeRingCertificates where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _<ᵇ_; discreteℕ)
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List using (List; []; _∷_; _++_; map)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Cubical.Algebra.CommRing
import Cubical.Algebra.Ring.Properties as RingProperties

module Certificates {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  open RingProperties.RingTheory (CommRing→Ring R)

  sum : List (fst R) → fst R
  sum [] = 0r
  sum (a ∷ as) = a + sum as

  accumulate : fst R → List (fst R) → fst R
  accumulate a [] = a
  accumulate a (b ∷ bs) = accumulate (a + b) bs

  accumulate-sum : (a : fst R) (as : List (fst R)) → accumulate a as ≡ a + sum as
  accumulate-sum a [] = sym (+IdR a)
  accumulate-sum a (b ∷ bs) = accumulate-sum (a + b) bs ∙ sym (+Assoc a b (sum bs))

  sum8 : (a b c d e f g h : fst R) → fst R
  sum8 a b c d e f g h = sum (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])

  flatten8 : (a b c d e f g h : fst R) →
    a + b + c + d + e + f + g + h ≡ sum8 a b c d e f g h
  flatten8 a b c d e f g h = accumulate-sum a (b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])

  sum8-cong : {a b c d e f g h a' b' c' d' e' f' g' h' : fst R} →
    a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → e ≡ e' → f ≡ f' → g ≡ g' → h ≡ h' →
    sum8 a b c d e f g h ≡ sum8 a' b' c' d' e' f' g' h'
  sum8-cong p q r s t u v w i = sum8 (p i) (q i) (r i) (s i) (t i) (u i) (v i) (w i)

  swap-adjacent : (before after : List (fst R)) (a b : fst R) →
    sum (before ++ (a ∷ b ∷ after)) ≡ sum (before ++ (b ∷ a ∷ after))
  swap-adjacent [] after a b = +Assoc-comm1 a b (sum after)
  swap-adjacent (c ∷ cs) after a b = cong (c +_) (swap-adjacent cs after a b)

  cancel-head : (a rest : fst R) → a + ((- a) + rest) ≡ rest
  cancel-head a rest = +Assoc a (- a) rest ∙ cong (_+ rest) (+InvR a) ∙ +IdL rest

  cancel-four : (a b c d : fst R) → sum8 a (- a) b (- b) c (- c) d (- d) ≡ 0r
  cancel-four a b c d = cancel-head a (sum (b ∷ (- b) ∷ c ∷ (- c) ∷ d ∷ (- d) ∷ [])) ∙
    cancel-head b (sum (c ∷ (- c) ∷ d ∷ (- d) ∷ [])) ∙
    cancel-head c (sum (d ∷ (- d) ∷ [])) ∙ cancel-head d 0r

  -- A certificate stores only adjacent-swap positions. Out-of-range positions
  -- act as identities; every program preserves the sum, for every input list.
  swapAt : ℕ → List (fst R) → List (fst R)
  swapAt zero (a ∷ b ∷ as) = b ∷ a ∷ as
  swapAt zero as = as
  swapAt (suc n) [] = []
  swapAt (suc n) (a ∷ as) = a ∷ swapAt n as

  swaps : List ℕ → List (fst R) → List (fst R)
  swaps [] as = as
  swaps (n ∷ ns) as = swaps ns (swapAt n as)

  abstract
    sum-swapAt : (n : ℕ) (as : List (fst R)) → sum as ≡ sum (swapAt n as)
    sum-swapAt zero [] = refl
    sum-swapAt zero (a ∷ []) = refl
    sum-swapAt zero (a ∷ b ∷ as) = +Assoc-comm1 a b (sum as)
    sum-swapAt (suc n) [] = refl
    sum-swapAt (suc n) (a ∷ as) = cong (a +_) (sum-swapAt n as)

    sum-swaps : (ns : List ℕ) (as : List (fst R)) → sum as ≡ sum (swaps ns as)
    sum-swaps [] as = refl
    sum-swaps (n ∷ ns) as = sum-swapAt n as ∙ sum-swaps ns (swapAt n as)

    sum8-permute : (ns : List ℕ) (a b c d e f g h : fst R) →
      sum8 a b c d e f g h ≡ sum (swaps ns (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    sum8-permute ns a b c d e f g h = sum-swaps ns (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])


  -- The syntax records a signed sum of atoms. Interpretation, additivity
  -- and zero-eliminating substitution are proved once, independently of
  -- the multiplication table and its dimension.
  data Additive (A : Type₀) : Type₀ where
    zeroE : Additive A
    atom : A → Additive A
    neg : Additive A → Additive A
    _⊕_ : Additive A → Additive A → Additive A
  infixl 6 _⊕_

  interpret : {A : Type₀} → Additive A → (A → fst R) → fst R
  interpret zeroE x = 0r
  interpret (atom a) x = x a
  interpret (neg e) x = - interpret e x
  interpret (e ⊕ f) x = interpret e x + interpret f x

  smart-neg : {A : Type₀} → Additive A → Additive A
  smart-neg zeroE = zeroE
  smart-neg e = neg e

  smart-add-right : {A : Type₀} → Additive A → Additive A → Additive A
  smart-add-right e zeroE = e
  smart-add-right e f = e ⊕ f

  smart-add : {A : Type₀} → Additive A → Additive A → Additive A
  smart-add zeroE f = f
  smart-add e f = smart-add-right e f

  substitute : {A B : Type₀} → (A → Additive B) → Additive A → Additive B
  substitute f zeroE = zeroE
  substitute f (atom a) = f a
  substitute f (neg e) = smart-neg (substitute f e)
  substitute f (e ⊕ g) = smart-add (substitute f e) (substitute f g)

  abstract
    interpret-add : {A : Type₀} (e : Additive A) (x y : A → fst R) →
      interpret e (λ a → x a + y a) ≡ interpret e x + interpret e y
    interpret-add zeroE x y = sym (+IdL 0r)
    interpret-add (atom a) x y = refl
    interpret-add (neg e) x y =
      cong (-_) (interpret-add e x y) ∙ sym (-Dist (interpret e x) (interpret e y))
    interpret-add (e ⊕ f) x y =
      cong₂ _+_ (interpret-add e x y) (interpret-add f x y) ∙
      +ShufflePairs (interpret e x) (interpret e y) (interpret f x) (interpret f y)

    smart-neg-sound : {A : Type₀} (e : Additive A) (x : A → fst R) →
      - interpret e x ≡ interpret (smart-neg e) x
    smart-neg-sound zeroE x = 0Selfinverse
    smart-neg-sound (atom a) x = refl
    smart-neg-sound (neg e) x = refl
    smart-neg-sound (e ⊕ f) x = refl

    smart-add-right-sound : {A : Type₀} (e f : Additive A) (x : A → fst R) →
      interpret e x + interpret f x ≡ interpret (smart-add-right e f) x
    smart-add-right-sound e zeroE x = +IdR (interpret e x)
    smart-add-right-sound e (atom a) x = refl
    smart-add-right-sound e (neg f) x = refl
    smart-add-right-sound e (f ⊕ g) x = refl

    smart-add-sound : {A : Type₀} (e f : Additive A) (x : A → fst R) →
      interpret e x + interpret f x ≡ interpret (smart-add e f) x
    smart-add-sound zeroE f x = +IdL (interpret f x)
    smart-add-sound (atom a) f x = smart-add-right-sound (atom a) f x
    smart-add-sound (neg e) f x = smart-add-right-sound (neg e) f x
    smart-add-sound (e ⊕ g) f x = smart-add-right-sound (e ⊕ g) f x

    substitute-sound : {A B : Type₀} (f : A → Additive B)
      (e : Additive A) (x : B → fst R) →
      interpret e (λ a → interpret (f a) x) ≡ interpret (substitute f e) x
    substitute-sound f zeroE x = refl
    substitute-sound f (atom a) x = refl
    substitute-sound f (neg e) x =
      cong (-_) (substitute-sound f e x) ∙ smart-neg-sound (substitute f e) x
    substitute-sound f (e ⊕ g) x =
      cong₂ _+_ (substitute-sound f e x) (substitute-sound f g x) ∙
      smart-add-sound (substitute f e) (substitute f g) x

  Bilinear : Type₀ → Type₀ → Type₀
  Bilinear A B = Additive (A × B)

  prod : {A B : Type₀} → A → B → Bilinear A B
  prod a b = atom (a , b)

  evaluate : {A B : Type₀} → Bilinear A B → (A → fst R) → (B → fst R) → fst R
  evaluate e x y = interpret e (λ p → x (fst p) · y (snd p))

  indicator : {A : Type₀} → (A → Bool) → A → fst R
  indicator f a = if f a then 1r else 0r

  select-left : {A B : Type₀} → (A → Bool) → A × B → Additive B
  select-left f (a , b) = if f a then atom b else zeroE

  select-right : {A B : Type₀} → (B → Bool) → A × B → Additive A
  select-right f (a , b) = if f b then atom a else zeroE

  abstract
    evaluate-add-left : {A B : Type₀} (e : Bilinear A B)
      (x y : A → fst R) (z : B → fst R) →
      evaluate e (λ a → x a + y a) z ≡ evaluate e x z + evaluate e y z
    evaluate-add-left e x y z =
      cong (interpret e) (funExt λ p → ·DistL+ (x (fst p)) (y (fst p)) (z (snd p))) ∙
      interpret-add e (λ p → x (fst p) · z (snd p)) (λ p → y (fst p) · z (snd p))

    evaluate-add-right : {A B : Type₀} (e : Bilinear A B)
      (x : A → fst R) (y z : B → fst R) →
      evaluate e x (λ b → y b + z b) ≡ evaluate e x y + evaluate e x z
    evaluate-add-right e x y z =
      cong (interpret e) (funExt λ p → ·DistR+ (x (fst p)) (y (snd p)) (z (snd p))) ∙
      interpret-add e (λ p → x (fst p) · y (snd p)) (λ p → x (fst p) · z (snd p))

    select-left-sound : {A B : Type₀} (f : A → Bool) (x : B → fst R) (p : A × B) →
      indicator f (fst p) · x (snd p) ≡ interpret (select-left f p) x
    select-left-sound f x (a , b) with f a
    ... | true = ·IdL (x b)
    ... | false = 0LeftAnnihilates (x b)

    select-right-sound : {A B : Type₀} (f : B → Bool) (x : A → fst R) (p : A × B) →
      x (fst p) · indicator f (snd p) ≡ interpret (select-right f p) x
    select-right-sound f x (a , b) with f b
    ... | true = ·IdR (x a)
    ... | false = 0RightAnnihilates (x a)

    evaluate-unit-left : {A B : Type₀} (e : Bilinear A B) (f : A → Bool) (x : B → fst R) →
      evaluate e (indicator f) x ≡ interpret (substitute (select-left f) e) x
    evaluate-unit-left e f x =
      cong (interpret e) (funExt (select-left-sound f x)) ∙ substitute-sound (select-left f) e x

    evaluate-unit-right : {A B : Type₀} (e : Bilinear A B) (f : B → Bool) (x : A → fst R) →
      evaluate e x (indicator f) ≡ interpret (substitute (select-right f) e) x
    evaluate-unit-right e f x =
      cong (interpret e) (funExt (select-right-sound f x)) ∙ substitute-sound (select-right f) e x

  -- Sorting needs no order axioms for this theorem: every comparison branch
  -- merely permutes the input sum. Concrete normal forms are checked below.
  insert : {A : Type₀} → (A → A → Bool) → A → List A → List A
  insert before a [] = a ∷ []
  insert before a (b ∷ bs) with before a b
  ... | true = a ∷ b ∷ bs
  ... | false = b ∷ insert before a bs

  sort : {A : Type₀} → (A → A → Bool) → List A → List A
  sort before [] = []
  sort before (a ∷ as) = insert before a (sort before as)

  sumMap : {A : Type₀} → (A → fst R) → List A → fst R
  sumMap f as = sum (map f as)

  abstract
    sumMap-append : {A : Type₀} (f : A → fst R) (as bs : List A) →
      sumMap f (as ++ bs) ≡ sumMap f as + sumMap f bs
    sumMap-append f [] bs = sym (+IdL (sumMap f bs))
    sumMap-append f (a ∷ as) bs =
      cong (f a +_) (sumMap-append f as bs) ∙ +Assoc (f a) (sumMap f as) (sumMap f bs)

    insert-sound : {A : Type₀} (before : A → A → Bool) (f : A → fst R)
      (a : A) (as : List A) → f a + sumMap f as ≡ sumMap f (insert before a as)
    insert-sound before f a [] = refl
    insert-sound before f a (b ∷ bs) with before a b
    ... | true = refl
    ... | false = +Assoc-comm1 (f a) (f b) (sumMap f bs) ∙
      cong (f b +_) (insert-sound before f a bs)

    sort-sound : {A : Type₀} (before : A → A → Bool) (f : A → fst R)
      (as : List A) → sumMap f as ≡ sumMap f (sort before as)
    sort-sound before f [] = refl
    sort-sound before f (a ∷ as) =
      cong (f a +_) (sort-sound before f as) ∙ insert-sound before f a (sort before as)

  data Signed (A : Type₀) : Type₀ where
    positive negative : A → Signed A

  signed-value : {A : Type₀} → (A → fst R) → Signed A → fst R
  signed-value f (positive a) = f a
  signed-value f (negative a) = - f a

  signed-index : {A : Type₀} → Signed A → A
  signed-index (positive a) = a
  signed-index (negative a) = a

  is-positive : {A : Type₀} → Signed A → Bool
  is-positive (positive a) = true
  is-positive (negative a) = false

  Monomial : Type₀
  Monomial = ℕ × ℕ

  monomial-value : (ℕ → fst R) → Monomial → fst R
  monomial-value x (a , b) = x a · x b

  ordered : ℕ → ℕ → Monomial
  ordered a b = if a <ᵇ b then (a , b) else (b , a)

  multiplySigned : Signed ℕ → Signed ℕ → Signed Monomial
  multiplySigned (positive a) (positive b) = positive (ordered a b)
  multiplySigned (positive a) (negative b) = negative (ordered a b)
  multiplySigned (negative a) (positive b) = negative (ordered a b)
  multiplySigned (negative a) (negative b) = positive (ordered a b)

  monomial-before : Monomial → Monomial → Bool
  monomial-before (a , b) (c , d) =
    if a <ᵇ c then true else if c <ᵇ a then false else b <ᵇ d

  signed-before : Signed Monomial → Signed Monomial → Bool
  signed-before a b =
    if monomial-before (signed-index a) (signed-index b) then true else
    if monomial-before (signed-index b) (signed-index a) then false else is-positive a

  discreteMonomial : Discrete Monomial
  discreteMonomial (a , b) (c , d) with discreteℕ a c | discreteℕ b d
  ... | yes p | yes q = yes (λ i → p i , q i)
  ... | no p | _ = no (λ q → p (cong fst q))
  ... | _ | no p = no (λ q → p (cong snd q))

  cancel-pair : {A : Type₀} → Discrete A → Signed A → Signed A → List (Signed A)
  cancel-pair same (positive a) (negative b) with same a b
  ... | yes _ = []
  ... | no _ = positive a ∷ negative b ∷ []
  cancel-pair same (positive a) (positive b) = positive a ∷ positive b ∷ []
  cancel-pair same (negative a) b = negative a ∷ b ∷ []

  cancel-pairs : {A : Type₀} → Discrete A → List (Signed A) → List (Signed A)
  cancel-pairs same [] = []
  cancel-pairs same (a ∷ []) = a ∷ []
  cancel-pairs same (a ∷ b ∷ as) = cancel-pair same a b ++ cancel-pairs same as

  normalise-monomials : List (Signed Monomial) → List (Signed Monomial)
  normalise-monomials as = cancel-pairs discreteMonomial (sort signed-before as)

  abstract
    ordered-sound : (x : ℕ → fst R) (a b : ℕ) →
      x a · x b ≡ monomial-value x (ordered a b)
    ordered-sound x a b with a <ᵇ b
    ... | true = refl
    ... | false = ·Comm (x a) (x b)

    multiplySigned-sound : (x : ℕ → fst R) (a b : Signed ℕ) →
      signed-value x a · signed-value x b ≡ signed-value (monomial-value x) (multiplySigned a b)
    multiplySigned-sound x (positive a) (positive b) = ordered-sound x a b
    multiplySigned-sound x (positive a) (negative b) =
      -DistR· (x a) (x b) ∙ cong (-_) (ordered-sound x a b)
    multiplySigned-sound x (negative a) (positive b) =
      -DistL· (x a) (x b) ∙ cong (-_) (ordered-sound x a b)
    multiplySigned-sound x (negative a) (negative b) =
      -DistL· (x a) (- x b) ∙ cong (-_) (-DistR· (x a) (x b)) ∙
      -Idempotent (x a · x b) ∙ ordered-sound x a b

    cancel-pair-sound : {A : Type₀} (same : Discrete A) (f : A → fst R) (a b : Signed A) →
      sumMap (signed-value f) (a ∷ b ∷ []) ≡ sumMap (signed-value f) (cancel-pair same a b)
    cancel-pair-sound same f (positive a) (negative b) with same a b
    ... | yes p = cong (λ b → f a + ((- f b) + 0r)) (sym p) ∙ cancel-head (f a) 0r
    ... | no _ = refl
    cancel-pair-sound same f (positive a) (positive b) = refl
    cancel-pair-sound same f (negative a) b = refl

    cancel-pairs-sound : {A : Type₀} (same : Discrete A) (f : A → fst R) (as : List (Signed A)) →
      sumMap (signed-value f) as ≡ sumMap (signed-value f) (cancel-pairs same as)
    cancel-pairs-sound same f [] = refl
    cancel-pairs-sound same f (a ∷ []) = refl
    cancel-pairs-sound same f (a ∷ b ∷ as) =
      sumMap-append (signed-value f) (a ∷ b ∷ []) as ∙
      cong₂ _+_ (cancel-pair-sound same f a b) (cancel-pairs-sound same f as) ∙
      sym (sumMap-append (signed-value f) (cancel-pair same a b) (cancel-pairs same as))

    normalise-sound : (f : Monomial → fst R) (as : List (Signed Monomial)) →
      sumMap (signed-value f) as ≡ sumMap (signed-value f) (normalise-monomials as)
    normalise-sound f as = sort-sound signed-before (signed-value f) as ∙
      cancel-pairs-sound discreteMonomial f (sort signed-before as)

    normalise-monomials-sound : (x : ℕ → fst R) (as : List (Signed Monomial)) →
      sumMap (signed-value (monomial-value x)) as ≡
      sumMap (signed-value (monomial-value x)) (normalise-monomials as)
    normalise-monomials-sound x as = normalise-sound (monomial-value x) as

  mapSigned : {A B : Type₀} → (A → B) → Signed A → Signed B
  mapSigned f (positive a) = positive (f a)
  mapSigned f (negative a) = negative (f a)

  flip-sign : {A : Type₀} → Signed A → Signed A
  flip-sign (positive a) = negative a
  flip-sign (negative a) = positive a

  flatten : {A : Type₀} → Additive A → List (Signed A)
  flatten zeroE = []
  flatten (atom a) = positive a ∷ []
  flatten (neg e) = map flip-sign (flatten e)
  flatten (e ⊕ f) = flatten e ++ flatten f

  abstract
    flip-sign-sound : {A : Type₀} (f : A → fst R) (a : Signed A) →
      - signed-value f a ≡ signed-value f (flip-sign a)
    flip-sign-sound f (positive a) = refl
    flip-sign-sound f (negative a) = -Idempotent (f a)

    negate-sum-sound : {A : Type₀} (f : A → fst R) (as : List (Signed A)) →
      - sumMap (signed-value f) as ≡ sumMap (signed-value f) (map flip-sign as)
    negate-sum-sound f [] = 0Selfinverse
    negate-sum-sound f (a ∷ as) =
      sym (-Dist (signed-value f a) (sumMap (signed-value f) as)) ∙
      cong₂ _+_ (flip-sign-sound f a) (negate-sum-sound f as)

    flatten-sound : {A : Type₀} (e : Additive A) (f : A → fst R) →
      interpret e f ≡ sumMap (signed-value f) (flatten e)
    flatten-sound zeroE f = refl
    flatten-sound (atom a) f = sym (+IdR (f a))
    flatten-sound (neg e) f =
      cong (-_) (flatten-sound e f) ∙ negate-sum-sound f (flatten e)
    flatten-sound (e ⊕ g) f = cong₂ _+_ (flatten-sound e f) (flatten-sound g f) ∙
      sym (sumMap-append (signed-value f) (flatten e) (flatten g))
