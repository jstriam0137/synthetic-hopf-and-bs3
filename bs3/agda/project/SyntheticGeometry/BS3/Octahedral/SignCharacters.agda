{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.SignCharacters where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; not; isSetBool)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Subgroup using (Subgroup; Subgroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; compGroupHom; GroupHom≡)
open import Cubical.Algebra.AbGroup.Base
  using (AbGroup; AbGroupStr; AbGroup→Group; compHom; invHom)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (toℕ; both-true)
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
  using (bool-eqb; bool-eqb-sound; implies; implies-sound)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Action as O
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.NormalGeneration as N

private
  variable ℓ ℓ' : Level

sign-group = BoolGroup
times = GroupStr._·_ (snd sign-group)

axial diagonal : B.Form → Bool
axial g = snd (O.rotate g (O.z-axis , true))
diagonal g = snd (O.rotate g (O.x-axis , true))

character : (H : Subgroup B.binary-octahedral-group) (member : B.Form → Bool)
  (membership : (x : fst (Subgroup→Group B.binary-octahedral-group H)) → member (fst x) ≡ true)
  (sign : B.Form → Bool)
  → B.all-forms (λ x → B.all-forms (λ y → implies (member x) (implies (member y)
      (bool-eqb (sign (B.multiply x y)) (times (sign x) (sign y)))))) ≡ true
  → GroupHom (Subgroup→Group B.binary-octahedral-group H) sign-group
character H member membership sign test = (λ x → sign (fst x)) , makeIsGroupHom
  (λ x y → bool-eqb-sound _ _
    (implies-sound (member (fst y)) _
      (implies-sound (member (fst x)) _
        (B.all-forms-sound
          (λ y → implies (member (fst x)) (implies (member y)
            (bool-eqb (sign (B.multiply (fst x) y)) (times (sign (fst x)) (sign y)))))
          (B.all-forms-sound
            (λ x → B.all-forms (λ y → implies (member x) (implies (member y)
              (bool-eqb (sign (B.multiply x y)) (times (sign x) (sign y)))))) test (fst x)) (fst y))
        (membership x)) (membership y)))

axial-character : GroupHom S.Q16 sign-group
axial-character = character S.q16 S.q16-member snd axial refl

diagonal-character : GroupHom S.Dic3 sign-group
diagonal-character = character S.dic3 S.dic3-member snd diagonal refl

signs-agree : (x : fst S.Common)
  → fst axial-character (fst S.common-q16 x) ≡ fst diagonal-character (fst S.common-dic3 x)
signs-agree (x , membership) = bool-eqb-sound _ _
  (implies-sound (S.dic3-member x) _
    (implies-sound (S.q16-member x) _
      (B.all-forms-sound (λ x → implies (S.q16-member x) (implies (S.dic3-member x)
        (bool-eqb (axial x) (diagonal x)))) refl x)
      (fst (both-true (S.q16-member x) (S.dic3-member x) membership)))
    (snd (both-true (S.q16-member x) (S.dic3-member x) membership)))

even : ℕ → Bool
even zero = true
even (suc n) = not (even n)

parity : B.Form → Bool
parity g = even (toℕ (snd (snd g)) + toℕ (fst (snd g)))

global-character : GroupHom B.binary-octahedral-group sign-group
global-character = parity , makeIsGroupHom (λ g h → bool-eqb-sound _ _
  (B.all-forms-sound (λ h → bool-eqb (parity (B.multiply g h)) (times (parity g) (parity h)))
    (B.all-forms-sound
      (λ g → B.all-forms (λ h → bool-eqb (parity (B.multiply g h)) (times (parity g) (parity h)))) refl g) h))

module Abelian (A : AbGroup ℓ) where
  open AbGroupStr (snd A) renaming (_+_ to _⊕_)

  conjugation : (u x : fst A) → (u ⊕ x) ⊕ (- u) ≡ x
  conjugation u x = cong (_⊕ (- u)) (+Comm u x)
    ∙ sym (+Assoc x u (- u)) ∙ cong (x ⊕_) (+InvR u) ∙ +IdR x

  involutive-image : {G : Group ℓ'} (f : GroupHom G (AbGroup→Group A))
    (u x : fst G)
    → GroupStr._·_ (snd G) (GroupStr._·_ (snd G) u x) (GroupStr.inv (snd G) u)
      ≡ GroupStr.inv (snd G) x
    → fst f x ⊕ fst f x ≡ 0g
  involutive-image {G = G} f u x equation = cong (fst f x ⊕_) image ∙ +InvR (fst f x)
    where
    open IsGroupHom (snd f)
    image : fst f x ≡ - fst f x
    image = sym (pres· (GroupStr._·_ (snd G) u x) (GroupStr.inv (snd G) u)
      ∙ cong₂ _⊕_ (pres· u x) (presinv u) ∙ conjugation (fst f u) (fst f x))
      ∙ cong (fst f) equation ∙ presinv x

  from-sign : (x : fst A) → x ⊕ x ≡ 0g → GroupHom sign-group (AbGroup→Group A)
  from-sign x square = value , makeIsGroupHom multiply
    where
    value : Bool → fst A
    value true = 0g
    value false = x
    multiply : (p q : Bool) → value (times p q) ≡ value p ⊕ value q
    multiply true q = sym (+IdL (value q))
    multiply false true = sym (+IdR x)
    multiply false false = sym square

  difference : {G : Group ℓ'} → GroupHom G (AbGroup→Group A)
    → GroupHom G (AbGroup→Group A) → GroupHom G (AbGroup→Group A)
  difference {G = G} f g = compHom G A f (invHom G A g)

  difference-zero : {G : Group ℓ'} (f g : GroupHom G (AbGroup→Group A)) (x : fst G)
    → fst (difference f g) x ≡ 0g → fst f x ≡ fst g x
  difference-zero f g x zero-difference =
    sym (sym (+Assoc (fst f x) (- fst g x) (fst g x))
      ∙ cong (fst f x ⊕_) (+InvL (fst g x)) ∙ +IdR (fst f x))
    ∙ cong (_⊕ fst g x) zero-difference ∙ +IdL (fst g x)

  signs-equal : (f g : GroupHom sign-group (AbGroup→Group A))
    → fst f false ≡ fst g false → f ≡ g
  signs-equal f g equation = GroupHom≡ (funExt λ
    { true → IsGroupHom.pres1 (snd f) ∙ sym (IsGroupHom.pres1 (snd g))
    ; false → equation })

  read-sign : GroupHom B.binary-octahedral-group (AbGroup→Group A)
    → GroupHom sign-group (AbGroup→Group A)
  read-sign f = from-sign (fst f B.a) (involutive-image f B.u B.a B.u-conjugates-a)

  global-characters : GroupHom sign-group (AbGroup→Group A)
    ≃ GroupHom B.binary-octahedral-group (AbGroup→Group A)
  global-characters = isoToEquiv (iso extend read-sign section retraction)
    where
    extend : GroupHom sign-group (AbGroup→Group A)
      → GroupHom B.binary-octahedral-group (AbGroup→Group A)
    extend = compGroupHom global-character
    section : (f : GroupHom B.binary-octahedral-group (AbGroup→Group A))
      → extend (read-sign f) ≡ f
    section f = GroupHom≡ (funExt λ g → difference-zero (extend (read-sign f)) f g
      (N.Binary.quarter-turn-normally-generates (difference (extend (read-sign f)) f)
        (+InvR (fst f B.a)) g))
    retraction : (f : GroupHom sign-group (AbGroup→Group A)) → read-sign (extend f) ≡ f
    retraction f = signs-equal _ _ refl
