{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveCartanFunctionals where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; ⊕-identityʳ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; _+ₕ_; 0ₕ)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul-distrib-right; mul-zero-right; mul-zero-left)
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan

total : ℕ → (ℕ → Bool) → Bool
total zero f = f 0
total (suc n) f = f (suc n) ⊕ total n f

congruent : ∀ n f g → (∀ j → j ≤ n → f j ≡ g j) → total n f ≡ total n g
congruent zero f g law = law 0 ≤-refl
congruent (suc n) f g law = cong₂ _⊕_ (law _ ≤-refl) (congruent n f g (λ j le → law j (≤-trans le ≤-sucℕ)))

module At (X : Type₀) where
  module C = Cartan.Construction X using (H; SqH⁺; SqH⁺-hom; cupH⁺; sumH; SqH⁺-Cartan; cartan-class-term; cartan-class-term-below)
  Coordinates = (n : ℕ) → AbGroupHom (coHomGr n ℤ/2 X) Scalars
  private
    distribute : ∀ n m (u v : C.H n) (w : C.H m) → C.cupH⁺ n m (u +ₕ v) w ≡ C.cupH⁺ n m u w +ₕ C.cupH⁺ n m v w
    distribute n m = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit)
      (λ u v w → cong ST.∣_∣₂ (funExt λ x → mul-distrib-right n m (u x) (v x) (w x)))
  zero-left : ∀ n m (w : C.H m) → C.cupH⁺ n m (0ₕ n) w ≡ 0ₕ (n + m)
  zero-left n m = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ w → cong ST.∣_∣₂ (funExt λ x → mul-zero-left n m (w x)))
  zero-right : ∀ n m (w : C.H n) → C.cupH⁺ n m w (0ₕ m) ≡ 0ₕ (n + m)
  zero-right n m = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ w → cong ST.∣_∣₂ (funExt λ x → mul-zero-right n m (w x)))

  append : (ρ : Coordinates) (m : ℕ) (w : C.H m) → Coordinates
  append ρ m w n = compGroupHom ((λ u → C.cupH⁺ n m u w) , makeIsGroupHom (λ u v → distribute n m u v w)) (ρ (n + m))
  square : (ρ : Coordinates) → ℕ → Coordinates
  square ρ i n = compGroupHom (C.SqH⁺-hom n i) (ρ (n + i))

  cast : (ρ : Coordinates) {n m : ℕ} (p : n ≡ m) (v : C.H n) → ρ m .fst (subst C.H p v) ≡ ρ n .fst v
  cast ρ {n} p v = J (λ m p → ρ m .fst (subst C.H p v) ≡ ρ n .fst v)
    (cong (ρ n .fst) (transportRefl v)) p

  private
    read-sum : (ρ : Coordinates) → ∀ d count (f : ℕ → C.H d) →
      ρ d .fst (C.sumH d (suc count) f) ≡ total count (λ j → ρ d .fst (f j))
    read-sum ρ d zero f = IsGroupHom.pres· (ρ d .snd) (f 0) (0ₕ d)
      ∙ cong (ρ d .fst (f 0) ⊕_) (IsGroupHom.pres1 (ρ d .snd)) ∙ ⊕-identityʳ _
    read-sum ρ d (suc n) f = IsGroupHom.pres· (ρ d .snd) (f (suc n)) (C.sumH d (suc n) f)
      ∙ cong (ρ d .fst (f (suc n)) ⊕_) (read-sum ρ d n f)

  cartan : (ρ : Coordinates) → ∀ n m i (u : C.H n) (v : C.H m) → square ρ i (n + m) .fst (C.cupH⁺ n m u v)
    ≡ total i (λ j → append ρ (m + j) (C.SqH⁺ m j v) (n + (i ∸ j)) .fst (C.SqH⁺ n (i ∸ j) u))
  cartan ρ n m i u v = cong (ρ d .fst) (C.SqH⁺-Cartan n m i u v) ∙ read-sum ρ d i _
    ∙ congruent i _ _ (λ j le → cong (ρ d .fst) (C.cartan-class-term-below n m i u v j le)
      ∙ cast ρ (cartan-summand-degree n m i j le) _)
    where d = (n + m) + i
