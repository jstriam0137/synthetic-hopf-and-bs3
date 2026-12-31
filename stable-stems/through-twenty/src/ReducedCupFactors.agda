{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReducedCupFactors where

-- A function of several sphere variables with values in a loop space
-- descends through the iterated smash when it is trivial on each axis.
-- The witnesses need no compatibility at intersections of the axes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (Smash; basel; baser; proj; gluel; gluer; ⋀→Smash; ⋀→Homogeneous≡)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso; ⋀S; _⌣S_)

module For {X : Type₀} (x : X) where
  private L = x ≡ x

  abstract
    ext : (m n : ℕ) {f g : S₊ (m + n) → L} →
      ((a : S₊ m) (b : S₊ n) → f (a ⌣S b) ≡ g (a ⌣S b)) → (z : S₊ (m + n)) → f z ≡ g z
    ext m n {f} {g} p z = cong f (sym (Iso.sec (SphereSmashIso m n) z))
      ∙ funExt⁻ (⋀→Homogeneous≡ {A = S₊∙ m} {B = S₊∙ n}
        {f = λ w → f (⋀S m n w)} {g = λ w → g (⋀S m n w)} (isHomogeneousPath X _) p) (Iso.inv (SphereSmashIso m n) z)
      ∙ cong g (Iso.sec (SphereSmashIso m n) z)

    factor : (m n : ℕ) (f : S₊ m → S₊ n → L) →
      ((b : S₊ n) → f (ptSn m) b ≡ refl) → ((a : S₊ m) → f a (ptSn n) ≡ refl) →
      Σ[ g ∈ (S₊ (m + n) → L) ] ((a : S₊ m) (b : S₊ n) → g (a ⌣S b) ≡ f a b)
    factor m n f l r = (λ z → h (⋀→Smash (Iso.inv (SphereSmashIso m n) z))) ,
      λ a b → cong (λ z → h (⋀→Smash z)) (Iso.ret (SphereSmashIso m n) (inr (a , b)))
      where
      h : Smash (S₊∙ m) (S₊∙ n) → L
      h basel = refl
      h baser = refl
      h (proj a b) = f a b
      h (gluel a j) = r a j
      h (gluer b j) = l b j

  abstract
    triple : (n : ℕ) (f : S₊ n → S₊ n → S₊ n → L) →
      ((b c : S₊ n) → f (ptSn n) b c ≡ refl) → ((a c : S₊ n) → f a (ptSn n) c ≡ refl) →
      ((a b : S₊ n) → f a b (ptSn n) ≡ refl) →
      Σ[ g ∈ (S₊ (n + n + n) → L) ] ((a b c : S₊ n) → g ((a ⌣S b) ⌣S c) ≡ f a b c)
    triple n f p q r = fst top , λ a b c → snd top (a ⌣S b) c ∙ snd (left c) a b
      where
      open import Cubical.HITs.Sn.Multiplication using (IdR⌣S)
      left : (c : S₊ n) → Σ[ g ∈ (S₊ (n + n) → L) ] ((a b : S₊ n) → g (a ⌣S b) ≡ f a b c)
      left c = factor n n (λ a b → f a b c) (λ b → p b c) (λ a → q a c)
      top : Σ[ g ∈ (S₊ (n + n + n) → L) ] ((z : S₊ (n + n)) (c : S₊ n) → g (z ⌣S c) ≡ fst (left c) z)
      top = factor (n + n) n (λ z c → fst (left c) z)
        (λ c → cong (fst (left c)) (sym (IdR⌣S {n} (ptSn n)))
          ∙ snd (left c) (ptSn n) (ptSn n) ∙ p (ptSn n) c)
        (ext n n {f = fst (left (ptSn n))} {g = λ _ → refl} λ a b → snd (left (ptSn n)) a b ∙ r a b)

  module Four (n : ℕ) where
    private
      A = S₊ n
      B = S₊ (n + n)
      o = ptSn n
      e = ptSn (n + n)
    abstract
      descend : (f : A → A → A → A → L) →
        ((b c d : A) → f o b c d ≡ refl) → ((a c d : A) → f a o c d ≡ refl) →
        ((a b d : A) → f a b o d ≡ refl) → ((a b c : A) → f a b c o ≡ refl) →
        Σ[ h ∈ (S₊ ((n + n) + (n + n)) → L) ]
         ((a b c d : A) → h ((a ⌣S b) ⌣S (c ⌣S d)) ≡ f a b c d)
      descend f p q r s = fst top , λ a b c d →
        snd top (a ⌣S b) (c ⌣S d) ∙ snd (right (a ⌣S b)) c d ∙ snd (left c d) a b
        where
        left : (c d : A) → Σ[ g ∈ (B → L) ] ((a b : A) → g (a ⌣S b) ≡ f a b c d)
        left = λ c d → factor n n (λ a b → f a b c d) (λ b → p b c d) (λ a → q a c d)
        u : B → A → A → L
        u x c d = fst (left c d) x
        right : (x : B) → Σ[ g ∈ (B → L) ] ((c d : A) → g (c ⌣S d) ≡ u x c d)
        right = λ x → factor n n (u x)
          (λ d → ext n n {f = λ y → u y o d} {g = λ _ → refl}
            (λ a b → snd (left o d) a b ∙ r a b d) x)
          (λ c → ext n n {f = λ y → u y c o} {g = λ _ → refl}
            (λ a b → snd (left c o) a b ∙ s a b c) x)
        v : B → B → L
        v x = fst (right x)
        open import Cubical.HITs.Sn.Multiplication using (IdR⌣S)
        top : Σ[ h ∈ (S₊ ((n + n) + (n + n)) → L) ] ((x y : B) → h (x ⌣S y) ≡ v x y)
        top = factor (n + n) (n + n) v
          (ext n n {f = v e} {g = λ _ → refl} λ c d → snd (right e) c d
            ∙ cong (fst (left c d)) (sym (IdR⌣S {n} o)) ∙ snd (left c d) o o ∙ p o c d)
          (λ x → cong (v x) (sym (IdR⌣S {n} o)) ∙ snd (right x) o o
            ∙ ext n n {f = λ y → u y o o} {g = λ _ → refl}
              (λ a b → snd (left o o) a b ∙ r a b o) x)
