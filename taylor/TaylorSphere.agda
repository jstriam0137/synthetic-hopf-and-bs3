{-# OPTIONS --safe --cubical --guardedness #-}
module TaylorSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; true≢false; _⊕_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Degree using (degree; degreeComp; degreeConst; degreeIdfun)
import Cubical.HITs.PropositionalTruncation as PT
open import Taylor using (module Theory; Parity)

module IntegerParity where
  -- Reduction modulo two of integer degrees, including negative degrees.
  open import Cubical.Data.Bool using (Bool; false; true; not; _⊕_; _and_; ⊕-identityʳ; ⊕-comm)
  open import Cubical.Data.Nat using (ℕ; zero; suc; isEven; isOdd)
  open import Cubical.Data.Int.Base as Z using (ℤ; pos; negsuc; sucℤ; predℤ; _+_; -_; _·_)

  odd : ℤ → Bool
  odd = Z.isOdd

  odd-zero : odd (pos 0) ≡ false
  odd-zero = refl

  odd-one : odd (pos 1) ≡ true
  odd-one = refl

  private
    complement : (n : ℕ) → isEven n ≡ not (isOdd n)
    complement zero = refl
    complement (suc zero) = refl
    complement (suc (suc n)) = complement n

    up : (x : ℤ) → odd (sucℤ x) ≡ not (odd x)
    up (pos n) = complement n
    up (negsuc zero) = refl
    up (negsuc (suc n)) = complement n

    down : (x : ℤ) → odd (predℤ x) ≡ not (odd x)
    down (pos zero) = refl
    down (pos (suc n)) = complement (suc n)
    down (negsuc n) = complement (suc n)

    flip-right : (a b : Bool) → not (a ⊕ b) ≡ (a ⊕ not b)
    flip-right false b = refl
    flip-right true b = refl

  odd-add : (x y : ℤ) → odd (x + y) ≡ (odd x ⊕ odd y)
  odd-add x (pos zero) = sym (⊕-identityʳ (odd x))
  odd-add x (pos (suc n)) =
    up (x + pos n) ∙ cong not (odd-add x (pos n))
    ∙ flip-right (odd x) (odd (pos n)) ∙ cong (odd x ⊕_) (sym (up (pos n)))
  odd-add x (negsuc zero) = down x ∙ ⊕-comm true (odd x)
  odd-add x (negsuc (suc n)) =
    down (x + negsuc n) ∙ cong not (odd-add x (negsuc n))
    ∙ flip-right (odd x) (odd (negsuc n)) ∙ cong (odd x ⊕_) (sym (down (negsuc n)))

  private
    negate : (x : ℤ) → odd (- x) ≡ odd x
    negate (pos zero) = refl
    negate (pos (suc n)) = refl
    negate (negsuc n) = refl

    toggle : (a b : Bool) → (b ⊕ (a and b)) ≡ (not a and b)
    toggle false false = refl
    toggle false true = refl
    toggle true false = refl
    toggle true true = refl

  odd-mul : (x y : ℤ) → odd (x · y) ≡ (odd x and odd y)
  odd-mul (pos zero) y = refl
  odd-mul (pos (suc n)) y =
    odd-add y (pos n · y) ∙ cong (odd y ⊕_) (odd-mul (pos n) y)
    ∙ toggle (odd (pos n)) (odd y) ∙ cong (_and odd y) (sym (up (pos n)))
  odd-mul (negsuc zero) y = negate y
  odd-mul (negsuc (suc n)) y =
    odd-add (- y) (negsuc n · y) ∙ cong₂ _⊕_ (negate y) (odd-mul (negsuc n) y)
    ∙ toggle (odd (negsuc n)) (odd y) ∙ cong (_and odd y) (sym (down (negsuc n)))

open IntegerParity using (odd; odd-zero; odd-one; odd-add; odd-mul)

-- The integral diagonal formula for an arbitrary (unpointed) binary
-- operation on a positive-dimensional sphere. No unit laws are assumed.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Int using (_+_; isSetℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereToPropElim)
open import Cubical.HITs.Sn.Degree using (degreeHom)
open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π∘∙; ∙Π-rUnit; ∙Π-lUnit)

module OnSphere (m : ℕ) where
  n = suc m
  S = S₊ n
  A = S₊∙ n
  b = ptSn n

  connected : (x : S) → PT.∥ x ≡ b ∥₁
  connected = sphereToPropElim m (λ _ → PT.squash₁) PT.∣ refl ∣₁

  private
    B = A ×∙ A

    left right : A →∙ B
    left  = (λ x → x , b) , refl
    right = (λ x → b , x) , refl

    total = ∙Π left right

    -- The sum of the two axes is the diagonal, by projecting to each
    -- factor. The pointedness proofs of the composites are refl ∙ refl.
    normalize : (g : S → S) (e : g b ≡ b)
      → Path (A →∙ A) (g , e ∙ refl) (g , e)
    normalize g e i = g , rUnit e (~ i)

    first : (fst , refl) ∘∙ total ≡ id∙ A
    first = ∙Π∘∙ m left right (fst , refl)
      ∙ cong₂ ∙Π (normalize (λ x → x) refl) (normalize (λ _ → b) refl)
      ∙ ∙Π-rUnit (id∙ A)

    second : (snd , refl) ∘∙ total ≡ id∙ A
    second = ∙Π∘∙ m left right (snd , refl)
      ∙ cong₂ ∙Π (normalize (λ _ → b) refl) (normalize (λ x → x) refl)
      ∙ ∙Π-lUnit (id∙ A)

    axes : (x : S) → fst total x ≡ (x , x)
    axes x i = fst (first i) x , fst (second i) x

  diagonal-degree : (h : S → S → S)
    → degree n (λ x → h x x) ≡ degree n (λ x → h x b) + degree n (h b)
  diagonal-degree h = PT.rec (isSetℤ _ _) based (connected (h b b))
    where
    based : h b b ≡ b
      → degree n (λ x → h x x) ≡ degree n (λ x → h x b) + degree n (h b)
    based e =
      cong (degree n) (funExt λ x → cong (fst H) (sym (axes x)))
      ∙ cong (λ u → degree n (fst u)) (∙Π∘∙ m left right H)
      ∙ degreeHom (H ∘∙ left) (H ∘∙ right)
      where
      H : B →∙ A
      H = (λ z → h (fst z) (snd z)) , e

  p : (S → S) → Bool
  p f = odd (degree n f)

  diagonal : (h : S → S → S)
    → p (λ x → h x x) ≡ (p (λ x → h x b) ⊕ p (h b))
  diagonal h = cong odd (diagonal-degree h)
    ∙ odd-add (degree n (λ x → h x b)) (degree n (h b))

  -- An unconditional example, even on S¹, S³ and S⁷. The diagonal of a
  -- homotopy-commutative operation has even degree, so cannot be the identity.
  no-commutative-idempotent : (h : S → S → S)
    → ((x y : S) → h x y ≡ h y x)
    → ((x : S) → h x x ≡ x)
    → ⊥
  no-commutative-idempotent h comm idem = true≢false
    (sym (cong odd (degreeIdfun n) ∙ odd-one)
     ∙ cong p (sym (funExt idem))
     ∙ diagonal h
     ∙ cong (_⊕ p (h b)) (cong p (funExt (λ x → comm x b)))
     ∙ cancel (p (h b)))
    where
    cancel : (a : Bool) → (a ⊕ a) ≡ false
    cancel true = refl
    cancel false = refl

  -- SphereLaws.binary-obstruction proves this condition using the order
  -- of the Whitehead square when n is outside {1,3,7}.
  BinaryObstruction : Type₀
  BinaryObstruction = (h : S → S → S)
    → p (λ x → h x b) ≡ true → p (h b) ≡ false

  parity : BinaryObstruction → Parity S b p
  Parity.connected (parity _) = connected
  Parity.identity (parity _) = cong odd (degreeIdfun n) ∙ odd-one
  Parity.constant (parity _) = cong odd (degreeConst n) ∙ odd-zero
  Parity.composition (parity _) f g = cong odd (degreeComp n f g)
    ∙ odd-mul (degree n f) (degree n g)
  Parity.diagonal (parity _) = diagonal
  Parity.exclusive (parity obstruction) = obstruction

  module Classification {Symbol : Type₀} (arity : Symbol → ℕ) where
    open Theory arity
    module _ {I : Type₀} (V : I → Type₀) (l r : (i : I) → Term (V i)) where
      open Laws V l r

      -- Produce a single two-element model for all the equations.
      -- Each homotopy may be supplied merely and separately.
      taylor : BinaryObstruction → (F : Algebra S)
        → ((i : I) → PT.∥ Valid F (l i) (r i) ∥₁)
        → Undemanding
      taylor obstruction F sat =
        T.choices , λ i → T.preserves-merely (l i) (r i) (sat i)
        where module T = Transfer (parity obstruction) F
