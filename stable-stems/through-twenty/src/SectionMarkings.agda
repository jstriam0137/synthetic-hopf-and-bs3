{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SectionMarkings where

-- Read a marking or a quotient in every section containing its stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At (s k : ℕ) where
  private
    X = Stem.G s 0
    Y = G s k
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    e = from-base s k

  to-section : GroupHom X Y
  to-section = GroupEquiv→GroupHom e
  to-base : GroupHom Y X
  to-base = GroupEquiv→GroupHom (invGroupEquiv e)
  up = fst to-section
  down = fst to-base

  project : {Q : Group₀} → GroupHom X Q → GroupHom Y Q
  project = compGroupHom to-base

  abstract
    base : (x : fst X) → down (up x) ≡ x
    base = retEq (fst e)
    section : (x : fst Y) → up (down x) ≡ x
    section = secEq (fst e)

    evaluates : {Q : Group₀} (f : GroupHom X Q) (x : fst X) →
      fst (project f) (up x) ≡ fst f x
    evaluates f x = cong (fst f) (base x)

    nonzero : {x : fst X} → (x ≡ A.1g → ⊥) → up x ≡ B.1g → ⊥
    nonzero {x} p q = p (sym (base x) ∙ cong down q ∙ pres1 (snd to-base))

    period : {n : ℕ} (x : fst X) → Period n X x → Period n Y (up x)
    period {n} = send {n = n} to-section

    exponent : {n : ℕ} → ((x : fst X) → Period n X x) → (y : fst Y) → Period n Y y
    exponent {n} p y = subst (Period n Y) (section y) (period {n} (down y) (p (down y)))

abstract
  on-classes : (s k : ℕ) (P : fst (G s k) → Type₀) → ((x : fst (G s k)) → isProp (P x)) →
    ((f : Stem.Representative s 0) → P (At.up s k ∣ f ∣₂)) → (x : fst (G s k)) → P x
  on-classes s k P prop test x = subst P (At.section s k x)
    (ST.elim {B = λ z → P (At.up s k z)} (λ _ → isProp→isSet (prop _)) test (At.down s k x))

  on-pairs : (s k t l : ℕ) (P : fst (G s k) → fst (G t l) → Type₀) →
    ((x : fst (G s k)) (y : fst (G t l)) → isProp (P x y)) →
    ((f : Stem.Representative s 0) (g : Stem.Representative t 0) →
      P (At.up s k ∣ f ∣₂) (At.up t l ∣ g ∣₂)) →
    (x : fst (G s k)) (y : fst (G t l)) → P x y
  on-pairs s k t l P prop test = on-classes s k (λ x → (y : fst (G t l)) → P x y)
    (λ x → isPropΠ (prop x)) λ f → on-classes t l (P _) (prop _) (test f)
