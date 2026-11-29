{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.IntegerModTwo where

-- A surjective homomorphism Z -> Z/2 is the standard reduction map.
-- This lets the geometric proof use the exact existing Pi4 presentation
-- without evaluating its large inverse or choosing a new generator.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Nat using (zero; suc; snotz)
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Nat.Order.Inductive using (isProp<ᵗ)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Fin.Literals
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.Group.ZAction
  using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ)

private
  variable
    ℓ : Level

integer-hom-determined-by-one : {G : Group ℓ}
  (f g : GroupHom ℤGroup G)
  → fst f (pos 1) ≡ fst g (pos 1)
  → (z : ℤ) → fst f z ≡ fst g z
integer-hom-determined-by-one {G = G} f g one z =
  cong (fst f) (sym (rUnitℤ·ℤ z))
  ∙ homPresℤ· f (pos 1) z
  ∙ cong (λ a → z ℤ[ G ]· a) one
  ∙ sym (homPresℤ· g (pos 1) z)
  ∙ cong (fst g) (rUnitℤ·ℤ z)

equivalence-is-surjective : {G H : Group ℓ} (e : GroupEquiv G H)
  → isSurjective (GroupEquiv→GroupHom e)
equivalence-is-surjective e y = PT.∣ invEq (fst e) y , secEq (fst e) y ∣₁

mod-two-one-not-zero : ¬ (Path (Fin 2) 1 0)
mod-two-one-not-zero p = snotz (cong fst p)

mod-two-cases : (x : Fin 2) → (x ≡ 0) ⊎ (x ≡ 1)
mod-two-cases (zero , p) = inl (Σ≡Prop (λ _ → isProp<ᵗ) refl)
mod-two-cases (suc zero , p) = inr (Σ≡Prop (λ _ → isProp<ᵗ) refl)
mod-two-cases (suc (suc n) , p) = Empty.rec p

surjective-integer-mod-two-preserves-one :
  (f : GroupHom ℤGroup (ℤGroup/ 2)) → isSurjective f
  → fst f (pos 1) ≡ 1
surjective-integer-mod-two-preserves-one f surj with mod-two-cases (fst f (pos 1))
... | inr one = one
... | inl zero-image = Empty.rec
  (PT.rec Empty.isProp⊥
    (λ { (z , p) → mod-two-one-not-zero (sym p ∙ image-zero z) })
    (surj 1))
  where
  image-zero : (z : ℤ) → fst f z ≡ 0
  image-zero z =
    cong (fst f) (sym (rUnitℤ·ℤ z))
    ∙ homPresℤ· f (pos 1) z
    ∙ cong (λ a → z ℤ[ ℤGroup/ 2 ]· a) zero-image
    ∙ rUnitℤ· (ℤGroup/ 2) z

mod-two-reduction : GroupHom ℤGroup (ℤGroup/ 2)
mod-two-reduction = ℤ→Fin 1 , isHomℤ→Fin 1

mod-two-reduction-one : fst mod-two-reduction (pos 1) ≡ 1
mod-two-reduction-one = Σ≡Prop (λ _ → isProp<ᵗ) refl

surjective-integer-mod-two-is-reduction :
  (f : GroupHom ℤGroup (ℤGroup/ 2)) → isSurjective f
  → (z : ℤ) → fst f z ≡ ℤ→Fin 1 z
surjective-integer-mod-two-is-reduction f surj =
  integer-hom-determined-by-one f mod-two-reduction
    (surjective-integer-mod-two-preserves-one f surj
     ∙ sym mod-two-reduction-one)

mod-two-double-is-zero : (x : Fin 2)
  → GroupStr._·_ (snd (ℤGroup/ 2)) x x ≡ 0
mod-two-double-is-zero = ℤ/2-elim refl refl

abstract
  equivalent-to-mod-two-double-is-zero : {G : Group ℓ}
    (e : GroupEquiv G (ℤGroup/ 2)) (x : fst G)
    → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)
  equivalent-to-mod-two-double-is-zero {G = G} e x =
    sym (retEq (fst e) (GroupStr._·_ (snd G) x x))
    ∙ cong (invEq (fst e))
        (IsGroupHom.pres· (snd e) x x
         ∙ mod-two-double-is-zero (equivFun (fst e) x)
         ∙ sym (IsGroupHom.pres1 (snd e)))
    ∙ retEq (fst e) (GroupStr.1g (snd G))
