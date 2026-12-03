{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CohomologyCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base using (Sq)
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.CartanSquares
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (sumBelowₖ)

open PlusBis

module Construction {ℓ} (A : Type ℓ) where
  H : ℕ → Type ℓ
  H n = coHom n ℤ/2 A

  SqH⁺ : (n i : ℕ) → H n → H (n + i)
  SqH⁺ n i = ST.map (λ f x → Sq⁺ n i (f x))

  cupH⁺ : (n m : ℕ) → H n → H m → H (n + m)
  cupH⁺ n m = ST.rec2 squash₂ (λ f g → ∣ (λ x → mul n m (f x) (g x)) ∣₂)

  abstract
    transport-representative : {n m : ℕ} (p : n ≡ m) (f : A → EM ℤ/2 n)
      → subst H p ∣ f ∣₂ ≡ ∣ (λ x → subst (EM ℤ/2) p (f x)) ∣₂
    transport-representative {n} = J
      (λ m p → (f : A → EM ℤ/2 n)
        → subst H p ∣ f ∣₂ ≡ ∣ (λ x → subst (EM ℤ/2) p (f x)) ∣₂)
      (λ f → transportRefl ∣ f ∣₂ ∙ cong ∣_∣₂ (funExt λ x → sym (transportRefl (f x))))

    cupH⁺-source : (n m : ℕ) (u : H n) (v : H m)
      → cupH⁺ n m u v ≡ subst H (+'≡+ n m) (u ⌣[ ℤ/2Ring ] v)
    cupH⁺-source n m = ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
      cong ∣_∣₂ (funExt λ x → mul-source n m (f x) (g x))
      ∙ sym (transport-representative (+'≡+ n m) (λ x → ⌣ₖ₂ {n = n} {m = m} (f x) (g x)))

    SqH⁺-bounded : (n i : ℕ) (p : i ≤ n) (u : H n)
      → SqH⁺ n i u ≡ subst H (square-output-degree n i) (SqH {A = A} n i p u)
    SqH⁺-bounded n i p = ST.elim (λ _ → isSetPathImplicit) λ f →
      cong ∣_∣₂ (funExt λ x → Sq⁺-bounded n i p (f x))
      ∙ sym (transport-representative (square-output-degree n i) (λ x → Sq n i p (f x)))

    SqH⁺-above : (n i : ℕ) → n < i → (u : H n) → SqH⁺ n i u ≡ 0ₕ (n + i)
    SqH⁺-above n i p = ST.elim (λ _ → isSetPathImplicit) λ f →
      cong ∣_∣₂ (funExt λ x → Sq⁺-above n i p (f x))

    SqH⁺-additive : (n i : ℕ) (u v : H n)
      → SqH⁺ n i (u +ₕ v) ≡ SqH⁺ n i u +ₕ SqH⁺ n i v
    SqH⁺-additive n i = ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
      cong ∣_∣₂ (funExt λ x → Sq⁺-additive n i (f x) (g x))

    SqH⁺-top : (n : ℕ) (u : H n) → SqH⁺ n n u ≡ cupH⁺ n n u u
    SqH⁺-top n = ST.elim (λ _ → isSetPathImplicit) λ f →
      cong ∣_∣₂ (funExt λ x → Sq⁺-top n (f x))

    SqH⁺-identity : (n : ℕ) (u : H n) → subst H (+-zero n) (SqH⁺ n 0 u) ≡ u
    SqH⁺-identity n = ST.elim (λ _ → isSetPathImplicit) λ f →
      transport-representative (+-zero n) (λ x → Sq⁺ n 0 (f x))
      ∙ cong ∣_∣₂ (funExt λ x → Sq⁺-identity n (f x))

  SqH⁺-hom : (n i : ℕ) → AbGroupHom (coHomGr n ℤ/2 A) (coHomGr (n + i) ℤ/2 A)
  SqH⁺-hom n i = SqH⁺ n i , makeIsGroupHom (SqH⁺-additive n i)

  sumH : (n count : ℕ) → (ℕ → H n) → H n
  sumH n zero f = 0ₕ n
  sumH n (suc count) f = f count +ₕ sumH n count f

  cartan-class-term : (n m i : ℕ) → H n → H m → ℕ → H ((n + m) + i)
  cartan-class-term n m i u v j = ST.rec2 squash₂
    (λ f g → ∣ (λ x → cartan-term n m i (f x) (g x) j) ∣₂) u v

  abstract
    sumH-representative : (n count : ℕ) (f : ℕ → A → EM ℤ/2 n)
      → ∣ (λ x → sumBelowₖ n count (λ j → f j x)) ∣₂ ≡ sumH n count (λ j → ∣ f j ∣₂)
    sumH-representative n zero f = refl
    sumH-representative n (suc count) f = cong (∣ f count ∣₂ +ₕ_) (sumH-representative n count f)

    cartan-class-term-below : (n m i : ℕ) (u : H n) (v : H m) (j : ℕ) (p : j ≤ i)
      → cartan-class-term n m i u v j
        ≡ subst H (cartan-summand-degree n m i j p)
            (cupH⁺ (n + (i ∸ j)) (m + j) (SqH⁺ n (i ∸ j) u) (SqH⁺ m j v))
    cartan-class-term-below n m i u v j p = ST.elim2
      {C = λ u v → cartan-class-term n m i u v j
        ≡ subst H (cartan-summand-degree n m i j p)
            (cupH⁺ (n + (i ∸ j)) (m + j) (SqH⁺ n (i ∸ j) u) (SqH⁺ m j v))}
      (λ _ _ → isSetPathImplicit)
      (λ f g → cong ∣_∣₂ (funExt λ x → cartan-term-below n m i (f x) (g x) j p)
        ∙ sym (transport-representative (cartan-summand-degree n m i j p)
            (λ x → mul (n + (i ∸ j)) (m + j) (Sq⁺ n (i ∸ j) (f x)) (Sq⁺ m j (g x))))) u v

    -- Conventional i+1-term Cartan, in actual mod-two cohomology. Every
    -- summand is identified with the cup of the corresponding actual
    -- square classes by cartan-class-term-below, and cupH⁺-source
    -- identifies this cup with the pinned library product.
    SqH⁺-Cartan : (n m i : ℕ) (u : H n) (v : H m)
      → SqH⁺ (n + m) i (cupH⁺ n m u v)
        ≡ sumH ((n + m) + i) (suc i) (cartan-class-term n m i u v)
    SqH⁺-Cartan n m i = ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
      cong ∣_∣₂ (funExt λ x → Sq⁺-Cartan n m i (f x) (g x))
      ∙ sumH-representative ((n + m) + i) (suc i) (λ j x → cartan-term n m i (f x) (g x) j)
