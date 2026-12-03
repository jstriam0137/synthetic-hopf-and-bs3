{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdmissibleWords where

-- C.4: the words are literal lists of actual Steenrod exponents, with the
-- outermost operation first.  All restrictions are propositions on lists.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.List using (List; []; _∷_; tail)

Word : Type
Word = List ℕ

degree : Word → ℕ
degree [] = 0
degree (a ∷ w) = a + degree w

excess : Word → ℕ
excess [] = 0
excess (a ∷ w) = a ∸ degree w

Fits : ℕ → Word → Type
Fits a [] = Unit
Fits a (b ∷ w) = b + b ≤ a

Admissible : Word → Type
Admissible [] = Unit
Admissible (a ∷ w) = (0 < a) × Fits a w × Admissible w

fits-prop : ∀ a w → isProp (Fits a w)
fits-prop a [] = isPropUnit
fits-prop a (b ∷ w) = isProp≤

admissible-prop : ∀ w → isProp (Admissible w)
admissible-prop [] = isPropUnit
admissible-prop (a ∷ w) = isProp× isProp≤ (isProp× (fits-prop a w) (admissible-prop w))

tail-degree-bounded : ∀ a w → Admissible (a ∷ w) → degree w ≤ a
tail-degree-bounded a [] h = zero-≤
tail-degree-bounded a (b ∷ w) h =
  ≤-trans (≤-+ˡ {k = b} (tail-degree-bounded b w (h .snd .snd))) (h .snd .fst)

head-recovered : ∀ a w → Admissible (a ∷ w) → excess (a ∷ w) + degree w ≡ a
head-recovered a w h = ≤-∸-+-cancel (tail-degree-bounded a w h)

excess≤degree : ∀ w → excess w ≤ degree w
excess≤degree [] = ≤-refl
excess≤degree (a ∷ w) = ≤-trans (∸-≤ a (degree w)) ≤SumLeft

Strict Limited : ℕ → Type
Strict n = Σ[ w ∈ Word ] Admissible w × (excess w < n)
Limited n = Σ[ w ∈ Word ] Admissible w × (excess w ≤ n)

strict-ext : ∀ {n} {x y : Strict n} → x .fst ≡ y .fst → x ≡ y
strict-ext = Σ≡Prop (λ w → isProp× (admissible-prop w) isProp≤)

limited-ext : ∀ {n} {x y : Limited n} → x .fst ≡ y .fst → x ≡ y
limited-ext = Σ≡Prop (λ w → isProp× (admissible-prop w) isProp≤)

top : ℕ → Word → Word
top n w = (n + degree w) ∷ w

top-excess : ∀ n w → excess (top n w) ≡ n
top-excess n w = +∸ n (degree w)

iterate-top : ℕ → ℕ → Word → Word
iterate-top n zero w = w
iterate-top n (suc r) w = top n (iterate-top n r w)

swap-sum : ∀ n a s → n + (a + s) ≡ (n + s) + a
swap-sum n a s = cong (n +_) (+-comm a s) ∙ +-assoc n s a

top-degree : ∀ n w → n + degree (top n w) ≡ (n + degree w) + (n + degree w)
top-degree n w = swap-sum n (n + degree w) (degree w)

iterated-degree : ∀ n r w → n + degree (iterate-top n r w) ≡ (2 ^ r) · (n + degree w)
iterated-degree n zero w = sym (+-zero (n + degree w))
iterated-degree n (suc r) w =
  top-degree n (iterate-top n r w)
  ∙ cong₂ _+_ (iterated-degree n r w) (iterated-degree n r w)
  ∙ ·-distribʳ k k (n + degree w)
  ∙ cong (_· (n + degree w)) (cong (k +_) (sym (+-zero k)))
  where k = 2 ^ r

module At (n : ℕ) (positive : 0 < n) where
  Parameters = Strict n × ℕ

  top-fits : ∀ w → Admissible w → excess w ≤ n → Fits (n + degree w) w
  top-fits [] h e = tt
  top-fits (a ∷ w) h e =
    subst (a + a ≤_) (sym (swap-sum n a (degree w)))
      (≤-+ʳ {k = a} (subst (_≤ n + degree w) (head-recovered a w h)
        (≤-+ʳ {k = degree w} e)))

  top-closed : (w : Limited n) → Limited n
  top-closed (w , h , e) =
    top n w , (<≤-trans positive ≤SumLeft , top-fits w h e , h) ,
      ≤-reflexive (top-excess n w)

  top-tail-limited : ∀ a w → Admissible (a ∷ w) → a ≡ n + degree w → excess w ≤ n
  top-tail-limited a [] h head = zero-≤
  top-tail-limited a (b ∷ w) h head =
    subst ((b ∸ degree w) ≤_) (+∸ n (degree w))
      (≤-∸-≤ b (n + degree w) (degree w)
        (≤-+-cancelʳ {k = b} (subst (b + b ≤_) (head ∙ swap-sum n b (degree w)) (h .snd .fst))))

  iter-closed : (v : Strict n) (r : ℕ) → Limited n
  iter-closed v zero = v .fst , v .snd .fst , <-weaken (v .snd .snd)
  iter-closed v (suc r) = top-closed (iter-closed v r)

  iter-computes : ∀ v r → iter-closed v r .fst ≡ iterate-top n r (v .fst)
  iter-computes v zero = refl
  iter-computes v (suc r) = cong (top n) (iter-computes v r)

  encode : Parameters → Limited n
  encode (v , r) = iter-closed v r

  word-of : Parameters → Word
  word-of (v , r) = iterate-top n r (v .fst)

  -- The inverse returns its reconstruction proof.  In the equal-excess
  -- branch it recurses on the proper list tail, without a choice principle.
  peel : ∀ w → Admissible w → excess w ≤ n → Σ[ t ∈ Parameters ] word-of t ≡ w
  peel [] h e = (([] , h , positive) , 0) , refl
  peel (a ∷ w) h e with ≤-split e
  ... | inl strict = (((a ∷ w) , h , strict) , 0) , refl
  ... | inr equal =
    let head = sym (head-recovered a w h) ∙ cong (_+ degree w) equal
        result = peel w (h .snd .snd) (top-tail-limited a w h head)
    in (result .fst .fst , suc (result .fst .snd)) ,
       (cong (top n) (result .snd) ∙ cong (_∷ w) (sym head))

  decode : Limited n → Parameters
  decode (w , h , e) = peel w h e .fst

  encode-decode : ∀ w → encode (decode w) ≡ w
  encode-decode (w , h , e) = limited-ext
    (iter-computes (peel w h e .fst .fst) (peel w h e .fst .snd) ∙ peel w h e .snd)

  unique : (v w : Strict n) (r s : ℕ)
    → iterate-top n r (v .fst) ≡ iterate-top n s (w .fst)
    → Path Parameters (v , r) (w , s)
  unique v w zero zero same = cong (_, zero) (strict-ext same)
  unique v w zero (suc s) same = Empty.rec
    (<→≢ (v .snd .snd) (cong excess same ∙ top-excess n (iterate-top n s (w .fst))))
  unique v w (suc r) zero same = Empty.rec
    (<→≢ (w .snd .snd) (cong excess (sym same) ∙ top-excess n (iterate-top n r (v .fst))))
  unique v w (suc r) (suc s) same =
    cong (λ t → t .fst , suc (t .snd)) (unique v w r s (cong tail same))

  decode-encode : ∀ t → decode (encode t) ≡ t
  decode-encode (v , r) =
    unique _ v _ r (peel _ _ _ .snd ∙ iter-computes v r)

  word-iso : Iso Parameters (Limited n)
  Iso.fun word-iso = encode
  Iso.inv word-iso = decode
  Iso.sec word-iso = encode-decode
  Iso.ret word-iso = decode-encode

  word-equivalence : Parameters ≃ Limited n
  word-equivalence = isoToEquiv word-iso

  encoded-degree : ∀ v r → n + degree (encode (v , r) .fst) ≡ (2 ^ r) · (n + degree (v .fst))
  encoded-degree v r = cong (λ w → n + degree w) (iter-computes v r) ∙ iterated-degree n r (v .fst)
