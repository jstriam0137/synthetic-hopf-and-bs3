{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SpherePairDetection where

-- An ordered pair of labels on an even sphere gives equal values in
-- either order after collapsing the axes. Conversely, testing a loop
-- on all sphere products is sufficient for an actual nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; isEvenT; isSetℕ; +-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; σS)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; _⌣S_; IdR⌣S; comm⌣S; S^-even; -S^; SphereSmashIso)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SmashProduct using (_⋀_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J

module Swap (n : ℕ) (even : isEvenT (n · n)) where
  private
    b = ptSn n
    abstract
      turn : (x y : S₊ n) → x ⌣S y ≡ y ⌣S x
      turn x y = comm⌣S x y
        ∙ cong (λ p → subst S₊ p (-S^ (n · n) (y ⌣S x))) (isSetℕ _ _ (+-comm n n) refl)
        ∙ transportRefl _ ∙ S^-even (n · n) _ even

  module Axes {Z : Type₀} (f : S₊ n → S₊ n → Z) (z : Z)
     (l : (x : S₊ n) → z ≡ f x b) (r : (y : S₊ n) → z ≡ f b y) where
    private
      -- A constant correction makes the two paths agree at the origin.
      r′ : (y : S₊ n) → z ≡ f b y
      r′ y = l b ∙ sym (r b) ∙ r y

      corner : l b ≡ r′ b
      corner = rUnit _ ∙ cong (l b ∙_) (sym (lCancel (r b)))

      out : S₊∙ n ⋀ S₊∙ n → Z
      out (P.inl tt) = z
      out (P.inr (x , y)) = f x y
      out (P.push (P.inl x) i) = l x i
      out (P.push (P.inr y) i) = r′ y i
      out (P.push (P.push tt j) i) = corner j i

      e = SphereSmashIso n n
    abstract
      swap : (x y : S₊ n) → f x y ≡ f y x
      swap x y = cong out (sym (Iso.ret e (P.inr (x , y)))
        ∙ cong (Iso.inv e) (turn x y) ∙ Iso.ret e (P.inr (y , x)))

module Detect (k : ℕ) {Z : Type₀} (z : Z) where
  n = suc k
  m = n + n
  module On (f : S₊ m → z ≡ z) (zero : (x y : S₊ n) → f (x ⌣S y) ≡ refl) where
    private
      g : S₊ (suc m) → Z
      g north = z
      g south = z
      g (merid s i) = f s i

      edge : (s : S₊ m) → cong g (σS s) ≡ f s
      edge s = cong-∙ g (merid s) (sym (merid (ptSn m)))
        ∙ cong (f s ∙_) (cong sym (sym (cong f (IdR⌣S {n = n} (ptSn n))) ∙ zero (ptSn n) (ptSn n))) ∙ sym (rUnit _)
      e = IsoSphereJoin n n
      null : (t : J.join (S₊ n) (S₊ n)) → g (Iso.fun e t) ≡ z
      null (J.inl x) = refl
      null (J.inr y) = refl
      null (J.push x y i) j = (edge (x ⌣S y) ∙ zero x y) j i
      vanish : g ≡ (λ _ → z)
      vanish = funExt λ x → sym (cong g (Iso.sec e x)) ∙ null (Iso.inv e x)

    abstract
      read : (s : S₊ m) → f s ≡ refl
      read s = sym (edge s) ∙ J (λ h _ → cong h (σS s) ≡ refl) refl (sym vanish)
