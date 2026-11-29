{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.BinaryOctahedral where

-- The 48 normal forms a^i u^j c^t of BinaryOctahedral.v.  The cross table
-- and arithmetic are the original source formulas.  Group laws below are
-- proved by the kernel's reduction of a finite Boolean test, with its
-- soundness theorem proved by induction in FiniteCheck.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
import Cubical.Data.Fin as Ordinal
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group₀; makeGroup)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck

Form : Type₀
Form = Triple 3 2 8

elt : ℕ → ℕ → ℕ → Form
elt t j i = literal 2 t , literal 1 j , literal 7 i

identity a u c : Form
identity = elt 0 0 0
a = elt 0 0 1
u = elt 0 1 0
c = elt 1 0 0

mod3 : ℕ → ℕ
mod3 3 = 0
mod3 4 = 1
mod3 n = n

mod8 : ℕ → ℕ
mod8 (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = mod8 n
mod8 n = n

cross : Fin 3 → (Fin 2 × Fin 8) → Form
cross t h with toℕ t | toℕ (fst h) | toℕ (snd h)
... | 0 | _ | _ = t , h
... | 1 | 0 | 0 = elt 1 0 0
... | 1 | 0 | 1 = elt 2 0 3
... | 1 | 0 | 2 = elt 1 1 5
... | 1 | 0 | 3 = elt 2 1 2
... | 1 | 0 | 4 = elt 1 0 4
... | 1 | 0 | 5 = elt 2 0 7
... | 1 | 0 | 6 = elt 1 1 1
... | 1 | 0 | _ = elt 2 1 6
... | 1 | _ | 0 = elt 2 1 0
... | 1 | _ | 1 = elt 1 1 3
... | 1 | _ | 2 = elt 2 0 1
... | 1 | _ | 3 = elt 1 0 6
... | 1 | _ | 4 = elt 2 1 4
... | 1 | _ | 5 = elt 1 1 7
... | 1 | _ | 6 = elt 2 0 5
... | 1 | _ | _ = elt 1 0 2
... | _ | 0 | 0 = elt 2 0 0
... | _ | 0 | 1 = elt 1 1 2
... | _ | 0 | 2 = elt 2 1 7
... | _ | 0 | 3 = elt 1 0 1
... | _ | 0 | 4 = elt 2 0 4
... | _ | 0 | 5 = elt 1 1 6
... | _ | 0 | 6 = elt 2 1 3
... | _ | 0 | _ = elt 1 0 5
... | _ | _ | 0 = elt 1 1 0
... | _ | _ | 1 = elt 2 0 6
... | _ | _ | 2 = elt 1 0 3
... | _ | _ | 3 = elt 2 1 1
... | _ | _ | 4 = elt 1 1 4
... | _ | _ | 5 = elt 2 0 2
... | _ | _ | 6 = elt 1 0 7
... | _ | _ | _ = elt 2 1 5

reverse-exponent : ℕ → ℕ → ℕ
reverse-exponent zero m = m
reverse-exponent (suc j) m = 8 ∸ m

carry : ℕ → ℕ → ℕ
carry zero k = 0
carry (suc j) zero = 0
carry (suc j) (suc k) = 4

parity : ℕ → ℕ → ℕ
parity 0 0 = 0
parity 1 1 = 0
parity j k = 1

dihedral-product : (Fin 2 × Fin 8) → (Fin 2 × Fin 8) → Fin 2 × Fin 8
dihedral-product (j , i) (k , m) =
  literal 1 (parity (toℕ j) (toℕ k)) ,
  literal 7 (mod8 (toℕ i + reverse-exponent (toℕ j) (toℕ m)
    + carry (toℕ j) (toℕ k)))

multiply : Form → Form → Form
multiply x y with cross (fst x) (snd y)
... | v , l = literal 2 (mod3 (toℕ v + toℕ (fst y))) , dihedral-product (snd x) l

reverse-third : ℕ → ℕ
reverse-third 0 = 0
reverse-third 1 = 2
reverse-third n = 1

reverse-dihedral : ℕ → ℕ → ℕ
reverse-dihedral 0 i = 8 ∸ i
reverse-dihedral j i = i + 4

inverse : Form → Form
inverse (t , j , i) =
  cross (literal 2 (reverse-third (toℕ t)))
    (j , literal 7 (mod8 (reverse-dihedral (toℕ j) (toℕ i))))

all-forms : (Form → Bool) → Bool
all-forms = all-triples 3 2 8

all-forms-sound : (p : Form → Bool) → all-forms p ≡ true → (x : Form) → p x ≡ true
all-forms-sound = all-triples-sound 3 2 8

form-eqb : Form → Form → Bool
form-eqb = triple-eqb {a = 3} {b = 2} {c = 8}

form-eqb-sound : (x y : Form) → form-eqb x y ≡ true → x ≡ y
form-eqb-sound = triple-eqb-sound {a = 3} {b = 2} {c = 8}

checked-unary : (f g : Form → Form)
  → all-forms (λ x → form-eqb (f x) (g x)) ≡ true
  → (x : Form) → f x ≡ g x
checked-unary f g h x = form-eqb-sound (f x) (g x)
  (all-forms-sound (λ x → form-eqb (f x) (g x)) h x)

checked-ternary : (f g : Form → Form → Form → Form)
  → all-forms (λ x → all-forms (λ y → all-forms (λ z → form-eqb (f x y z) (g x y z)))) ≡ true
  → (x y z : Form) → f x y z ≡ g x y z
checked-ternary f g h x y z = form-eqb-sound (f x y z) (g x y z)
  (all-forms-sound (λ z → form-eqb (f x y z) (g x y z))
    (all-forms-sound (λ y → all-forms (λ z → form-eqb (f x y z) (g x y z)))
      (all-forms-sound
        (λ x → all-forms (λ y → all-forms (λ z → form-eqb (f x y z) (g x y z)))) h x)
      y) z)

abstract
  right-identity : (x : Form) → multiply x identity ≡ x
  right-identity = checked-unary (λ x → multiply x identity) (idfun Form) refl

  left-identity : (x : Form) → multiply identity x ≡ x
  left-identity = checked-unary (multiply identity) (idfun Form) refl

  right-inverse : (x : Form) → multiply x (inverse x) ≡ identity
  right-inverse = checked-unary (λ x → multiply x (inverse x)) (λ _ → identity) refl

  left-inverse : (x : Form) → multiply (inverse x) x ≡ identity
  left-inverse = checked-unary (λ x → multiply (inverse x) x) (λ _ → identity) refl

power : Form → ℕ → Form
power x zero = identity
power x (suc n) = multiply x (power x n)

abstract
  normal-form : (x : Form) →
    x ≡ multiply (multiply (power a (toℕ (snd (snd x))))
                         (power u (toℕ (fst (snd x)))))
                 (power c (toℕ (fst x)))
  normal-form = checked-unary (idfun Form)
    (λ x → multiply (multiply (power a (toℕ (snd (snd x))))
                              (power u (toℕ (fst (snd x)))))
                    (power c (toℕ (fst x)))) refl

-- Eliminate a binary octahedral element by its normal form.  This applies
-- to proof-relevant families as well as to predicates with unique proofs.
normal-form-induction : ∀ {ℓ} (P : Form → Type ℓ)
  → P identity → P a → P u → P c
  → ((x y : Form) → P x → P y → P (multiply x y))
  → (x : Form) → P x
normal-form-induction P eP aP uP cP prodP x =
  subst P (sym (normal-form x))
    (prodP _ _ (prodP _ _ (powP a aP (toℕ (snd (snd x))))
                            (powP u uP (toℕ (fst (snd x)))))
               (powP c cP (toℕ (fst x))))
  where
  powP : (g : Form) → P g → (n : ℕ) → P (power g n)
  powP g gP zero = eP
  powP g gP (suc n) = prodP _ _ gP (powP g gP n)

-- The right nucleus is closed under multiplication.  Checking the three
-- normal-form generators therefore proves associativity on every element.
private
  RightNuclear : Form → Type₀
  RightNuclear w = (x y : Form) → multiply x (multiply y w) ≡ multiply (multiply x y) w

  nuclear-product : {v w : Form} → RightNuclear v → RightNuclear w
    → RightNuclear (multiply v w)
  nuclear-product {v} {w} pv pw x y =
    cong (multiply x) (pw y v)
    ∙ pw x (multiply y v)
    ∙ cong (λ z → multiply z w) (pv x y)
    ∙ sym (pw (multiply x y) v)

  nuclear-identity : RightNuclear identity
  nuclear-identity x y = cong (multiply x) (right-identity y) ∙ sym (right-identity (multiply x y))

  generator-test : (v x y : Form) → Bool
  generator-test v x y = form-eqb (multiply x (multiply y v)) (multiply (multiply x y) v)

  generator-sound : (v : Form) → all-forms (λ x → all-forms (generator-test v x)) ≡ true
    → RightNuclear v
  generator-sound v certificate x y =
    form-eqb-sound _ _
      (all-forms-sound (generator-test v x)
        (all-forms-sound (λ z → all-forms (generator-test v z)) certificate x) y)

  abstract
    nuclear-a : RightNuclear a
    nuclear-a = generator-sound a refl

    nuclear-u : RightNuclear u
    nuclear-u = generator-sound u refl

    nuclear-c : RightNuclear c
    nuclear-c = generator-sound c refl

abstract
  associative : (x y z : Form) → multiply x (multiply y z) ≡ multiply (multiply x y) z
  associative x y z = normal-form-induction RightNuclear nuclear-identity
    nuclear-a nuclear-u nuclear-c (λ v w → nuclear-product {v} {w}) z x y

binary-octahedral-group : Group₀
binary-octahedral-group = makeGroup identity multiply inverse
  (isSet× (isSetFin {m = 3}) (isSet× (isSetFin {m = 2}) (isSetFin {m = 8}))) associative
  right-identity left-identity right-inverse left-inverse

form-order : Form ≃ Ordinal.Fin 48
form-order = compEquiv
  (Σ-cong-equiv (ordinal-equiv 3)
    (λ _ → compEquiv (Σ-cong-equiv (ordinal-equiv 2) (λ _ → ordinal-equiv 8))
       (Ordinal.factorEquiv {n = 2} {m = 8})))
  (Ordinal.factorEquiv {n = 3} {m = 16})

minus-one d : Form
minus-one = elt 0 0 4
d = multiply minus-one c

u-squared : power u 2 ≡ minus-one
u-squared = refl

a-fourth : power a 4 ≡ minus-one
a-fourth = refl

d-cubed : power d 3 ≡ minus-one
d-cubed = refl

u-conjugates-a : multiply (multiply u a) (inverse u) ≡ inverse a
u-conjugates-a = refl

u-conjugates-d : multiply (multiply u d) (inverse u) ≡ inverse d
u-conjugates-d = refl

minus-one-squared : power minus-one 2 ≡ identity
minus-one-squared = refl

