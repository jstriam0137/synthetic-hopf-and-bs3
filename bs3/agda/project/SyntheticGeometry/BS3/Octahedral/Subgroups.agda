{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Subgroups where

-- The two geometric stabilizers Q16 and Dic3 and their common cyclic
-- subgroup, with checked subgroup operations and exact cardinalities.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; _and_; _or_; isSetBool; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _≡ᵇ_)
import Cubical.Data.Fin as Ordinal
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Subgroup using (Subgroup; isSubgroup; Subgroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral

form-exhaustion : Exhaustion Form
form-exhaustion = triple-exhaustion 3 2 8

checked-subgroup : (p : Form → Bool) → p identity ≡ true
  → all-forms (λ x → all-forms (λ y → implies (p x) (implies (p y) (p (multiply x y))))) ≡ true
  → all-forms (λ x → implies (p x) (p (inverse x))) ≡ true
  → Subgroup binary-octahedral-group
checked-subgroup p pe pm pi .fst x = (p x ≡ true) , isSetBool (p x) true
checked-subgroup p pe pm pi .snd .isSubgroup.id-closed = pe
checked-subgroup p pe pm pi .snd .isSubgroup.op-closed {x} {y} px py =
  implies-sound (p y) (p (multiply x y))
    (implies-sound (p x) (implies (p y) (p (multiply x y)))
      (all-forms-sound (λ y → implies (p x) (implies (p y) (p (multiply x y))))
        (all-forms-sound (λ x → all-forms (λ y → implies (p x) (implies (p y) (p (multiply x y))))) pm x) y)
      px) py
checked-subgroup p pe pm pi .snd .isSubgroup.inv-closed {x} px =
  implies-sound (p x) (p (inverse x))
    (all-forms-sound (λ x → implies (p x) (p (inverse x))) pi x) px

q16-member : Form → Bool
q16-member x = eq-fin 3 (fst x) (literal 2 0)

dic3-member : Form → Bool
dic3-member x = eq-fin 8 (snd (snd x)) (literal 7 0)
  or eq-fin 8 (snd (snd x)) (literal 7 4)

common-member : Form → Bool
common-member x = q16-member x and dic3-member x

q16 dic3 common : Subgroup binary-octahedral-group
q16 = checked-subgroup q16-member refl refl refl
dic3 = checked-subgroup dic3-member refl refl refl
common = checked-subgroup common-member refl refl refl

Q16 Dic3 Common : Group₀
Q16 = Subgroup→Group binary-octahedral-group q16
Dic3 = Subgroup→Group binary-octahedral-group dic3
Common = Subgroup→Group binary-octahedral-group common

q16-inclusion : GroupHom Q16 binary-octahedral-group
q16-inclusion = fst , makeIsGroupHom (λ _ _ → refl)

dic3-inclusion : GroupHom Dic3 binary-octahedral-group
dic3-inclusion = fst , makeIsGroupHom (λ _ _ → refl)

common-q16 : GroupHom Common Q16
common-q16 .fst (x , p) = x , fst (both-true (q16-member x) (dic3-member x) p)
common-q16 .snd = makeIsGroupHom
  (λ _ _ → Σ≡Prop (λ x → isSetBool (q16-member x) true) refl)

common-dic3 : GroupHom Common Dic3
common-dic3 .fst (x , p) = x , snd (both-true (q16-member x) (dic3-member x) p)
common-dic3 .snd = makeIsGroupHom
  (λ _ _ → Σ≡Prop (λ x → isSetBool (dic3-member x) true) refl)

common-square : (x : fst Common)
  → q16-inclusion .fst (common-q16 .fst x) ≡ dic3-inclusion .fst (common-dic3 .fst x)
common-square x = refl

digits : ℕ → ℕ → ℕ × ℕ
digits width zero = 0 , 0
digits width (suc n) with digits width n
... | q , r = if suc r ≡ᵇ width then (suc q , 0) else (q , suc r)

decode : ℕ → ℕ → ℕ → Form
decode width stride k with digits width k
... | q , i with digits 2 q
... | t , j = elt t j (i · stride)

encode : ℕ → ℕ → Form → ℕ
encode width stride (t , j , i) =
  fst (digits stride (toℕ i)) + width · (toℕ j + 2 · toℕ t)

Members : (Form → Bool) → Type₀
Members p = Σ[ x ∈ Form ] p x ≡ true

membership-enumeration : (p : Form → Bool) (n width stride : ℕ)
  → all-fin (suc n) (λ k → p (decode width stride (toℕ k))) ≡ true
  → all-fin (suc n) (λ k → eq-fin (suc n)
      (literal n (encode width stride (decode width stride (toℕ k)))) k) ≡ true
  → all-forms (λ x → implies (p x) (form-eqb
      (decode width stride (toℕ (literal n (encode width stride x)))) x)) ≡ true
  → Fin (suc n) ≃ Members p
membership-enumeration p n width stride range section retraction =
  isoToEquiv (iso forward backward forward-backward backward-forward)
  where
  forward : Fin (suc n) → Members p
  forward k = decode width stride (toℕ k) ,
    all-fin-sound (suc n) (λ k → p (decode width stride (toℕ k))) range k
  backward : Members p → Fin (suc n)
  backward (x , _) = literal n (encode width stride x)
  forward-backward : (x : Members p) → forward (backward x) ≡ x
  forward-backward (x , px) = Σ≡Prop (λ x → isSetBool (p x) true)
    (form-eqb-sound _ x
      (implies-sound (p x)
        (form-eqb (decode width stride (toℕ (literal n (encode width stride x)))) x)
        (all-forms-sound
          (λ x → implies (p x) (form-eqb
            (decode width stride (toℕ (literal n (encode width stride x)))) x)) retraction x)
        px))
  backward-forward : (k : Fin (suc n)) → backward (forward k) ≡ k
  backward-forward k = eq-fin-sound (suc n) _ k
    (all-fin-sound (suc n)
      (λ k → eq-fin (suc n) (literal n (encode width stride (decode width stride (toℕ k)))) k)
      section k)

q16-order : fst Q16 ≃ Ordinal.Fin 16
q16-order = compEquiv
  (invEquiv (membership-enumeration q16-member 15 8 1 refl refl refl)) (ordinal-equiv 16)

dic3-order : fst Dic3 ≃ Ordinal.Fin 12
dic3-order = compEquiv
  (invEquiv (membership-enumeration dic3-member 11 2 4 refl refl refl)) (ordinal-equiv 12)

common-order : fst Common ≃ Ordinal.Fin 4
common-order = compEquiv
  (invEquiv (membership-enumeration common-member 3 2 4 refl refl refl)) (ordinal-equiv 4)

common-generator : fst Common
common-generator = u , refl
