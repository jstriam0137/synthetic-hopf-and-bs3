{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxialCharacters where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (true; false; isSetBool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group; compHom)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (toℕ)
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection using (implies; implies-sound)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C

private
  variable ℓ : Level

a16 u16 : fst S.Q16
a16 = B.a , refl
u16 = B.u , refl
module Q = GroupStr (snd S.Q16)

power : fst S.Q16 → ℕ → fst S.Q16
power x zero = Q.1g
power x (suc n) = x Q.· power x n

raw-power : (x : fst S.Q16) (n : ℕ) → fst (power x n) ≡ B.power (fst x) n
raw-power x zero = refl
raw-power x (suc n) = cong (B.multiply (fst x)) (raw-power x n)

normal : (x : fst S.Q16)
  → x ≡ power a16 (toℕ (snd (snd (fst x)))) Q.· power u16 (toℕ (fst (snd (fst x))))
normal (x , member) = Σ≡Prop (λ g → isSetBool (S.q16-member g) true)
  (B.form-eqb-sound _ _
    (implies-sound (S.q16-member x) _
      (B.all-forms-sound (λ x → implies (S.q16-member x) (B.form-eqb x
        (B.multiply (B.power B.a (toℕ (snd (snd x)))) (B.power B.u (toℕ (fst (snd x))))))) refl x) member)
    ∙ cong₂ B.multiply (sym (raw-power a16 (toℕ (snd (snd x)))))
        (sym (raw-power u16 (toℕ (fst (snd x))))))

on-generators : {G : Group ℓ} (f g : GroupHom S.Q16 G)
  → fst f a16 ≡ fst g a16 → fst f u16 ≡ fst g u16 → f ≡ g
on-generators {G = G} f g a-equal u-equal = GroupHom≡ (funExt compare)
  where
  open GroupStr (snd G)
  powers-agree : (x : fst S.Q16) (n : ℕ)
    → fst f x ≡ fst g x → fst f (power x n) ≡ fst g (power x n)
  powers-agree x zero h = IsGroupHom.pres1 (snd f) ∙ sym (IsGroupHom.pres1 (snd g))
  powers-agree x (suc n) h = IsGroupHom.pres· (snd f) x (power x n)
    ∙ cong₂ _·_ h (powers-agree x n h) ∙ sym (IsGroupHom.pres· (snd g) x (power x n))
  compare : (x : fst S.Q16) → fst f x ≡ fst g x
  compare x = cong (fst f) (normal x)
    ∙ IsGroupHom.pres· (snd f)
        (power a16 (toℕ (snd (snd (fst x))))) (power u16 (toℕ (fst (snd (fst x)))))
    ∙ cong₂ _·_ (powers-agree a16 (toℕ (snd (snd (fst x)))) a-equal)
        (powers-agree u16 (toℕ (fst (snd (fst x)))) u-equal)
    ∙ sym (IsGroupHom.pres· (snd g)
        (power a16 (toℕ (snd (snd (fst x))))) (power u16 (toℕ (fst (snd (fst x))))))
    ∙ cong (fst g) (sym (normal x))

global : GroupHom S.Q16 C.sign-group
global = compGroupHom S.q16-inclusion C.global-character

module Abelian (A : AbGroup ℓ) where
  open AbGroupStr (snd A)
  module CA = C.Abelian A

  a-square : (f : GroupHom S.Q16 (AbGroup→Group A)) → fst f a16 + fst f a16 ≡ 0g
  a-square f = CA.involutive-image f u16 a16
    (Σ≡Prop (λ g → isSetBool (S.q16-member g) true) refl)

  u-square : (f : GroupHom S.Q16 (AbGroup→Group A)) → fst f u16 + fst f u16 ≡ 0g
  u-square f = sym (IsGroupHom.pres· (snd f) u16 u16)
    ∙ cong (fst f) (Σ≡Prop (λ g → isSetBool (S.q16-member g) true) refl)
    ∙ IsGroupHom.pres· (snd f) (a16 Q.· a16) (a16 Q.· a16)
    ∙ cong₂ _+_ (IsGroupHom.pres· (snd f) a16 a16 ∙ a-square f)
        (IsGroupHom.pres· (snd f) a16 a16 ∙ a-square f)
    ∙ +IdL 0g

  Chars = GroupHom C.sign-group (AbGroup→Group A)

  combine : Chars × Chars → GroupHom S.Q16 (AbGroup→Group A)
  combine (f , g) = compHom S.Q16 A
    (compGroupHom C.axial-character f) (compGroupHom global g)

  separate : GroupHom S.Q16 (AbGroup→Group A) → Chars × Chars
  separate f = CA.difference (CA.from-sign (fst f u16) (u-square f))
    (CA.from-sign (fst f a16) (a-square f)) , CA.from-sign (fst f a16) (a-square f)

  axial-characters : (Chars × Chars) ≃ GroupHom S.Q16 (AbGroup→Group A)
  axial-characters = isoToEquiv (iso combine separate section retraction)
    where
    section : (f : GroupHom S.Q16 (AbGroup→Group A)) → combine (separate f) ≡ f
    section f = on-generators _ _
      (cong (_+ fst f a16) (+InvR 0g) ∙ +IdL (fst f a16))
      (sym (+Assoc (fst f u16) (- fst f a16) (fst f a16))
        ∙ cong (fst f u16 +_) (+InvL (fst f a16)) ∙ +IdR (fst f u16))
    retraction : (p : Chars × Chars) → separate (combine p) ≡ p
    retraction (f , g) = ΣPathP
      (CA.signs-equal _ _
        (cong (λ x → (fst f false + fst g false) + (- x))
          (cong (_+ fst g false) (IsGroupHom.pres1 (snd f)) ∙ +IdL (fst g false))
        ∙ sym (+Assoc (fst f false) (fst g false) (- fst g false))
        ∙ cong (fst f false +_) (+InvR (fst g false)) ∙ +IdR (fst f false))
      , CA.signs-equal _ _
          (cong (_+ fst g false) (IsGroupHom.pres1 (snd f)) ∙ +IdL (fst g false)))
