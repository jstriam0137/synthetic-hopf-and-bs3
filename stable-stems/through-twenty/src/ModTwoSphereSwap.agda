{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ModTwoSphereSwap where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; isSetℕ; +-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_; comm⌣S; -S^; SphereSmashIso)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SmashProduct using (_⋀_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
open import Cubical.Foundations.Path using (sym≡cong-sym)
open import Cubical.Data.Nat using (zero)
open import Cubical.HITs.Sn using (invSphere)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (Iso-EM-ΩEM+1; EM→ΩEM+1-sym; EM→ΩEM+1)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (-ₖConst-ℤ/2-gen)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
module Invert (n : ℕ) (Z : Pointed₀) where
  X = S₊∙ (suc n)
  X' = S₊∙ (suc (suc n))
  Y = Ω Z
  adj = ΩSuspAdjointIso {A = X} {B = Y}
  direct : (g : X →∙ Ω Y) (x : typ X') →
    fst (Iso.fun adj g) (invSphere x) ≡ sym (fst (Iso.fun adj g) x)
  direct g north = refl
  direct g south = refl
  direct g (merid a i) j = sym≡cong-sym (fst g a) j i

  abstract
    reflects : (f : typ X' → typ Y) → f (pt X') ≡ refl →
      (x : typ X') → f (invSphere x) ≡ sym (f x)
    reflects f p x = sym (cong (λ h → fst h (invSphere x)) r)
      ∙ direct (Iso.inv adj (f , p)) x ∙ cong (λ h → sym (fst h x)) r
      where
      r : Iso.fun adj (Iso.inv adj (f , p)) ≡ (f , p)
      r = Iso.sec adj (f , p)

module At (i : ℕ) where
  private
    n = 3 + i
    m = n + n
  Z = EM∙ ℤ/2 (suc m)
  L = typ (Ω Z)

  abstract
    same : (x : L) → sym x ≡ x
    same x = cong sym (sym (Iso.sec e x)) ∙ sym (EM→ΩEM+1-sym {G = ℤ/2} m (Iso.inv e x))
      ∙ cong (EM→ΩEM+1 {G = ℤ/2} m) (-ₖConst-ℤ/2-gen m (Iso.inv e x)) ∙ Iso.sec e x
      where
      e : Iso (Cubical.Homotopy.EilenbergMacLane.Base.EM ℤ/2 m) L
      e = Iso-EM-ΩEM+1 {G = ℤ/2} m

    turn : (a b : L) → a ∙ sym a ∙ b ≡ b
    turn a b = assoc a (sym a) b ∙ cong (_∙ b) (rCancel a) ∙ sym (lUnit b)

    fixed : (f : S₊ m → L) (x : S₊ m) → f (invSphere x) ≡ f x
    fixed f x = sym (turn a (f (invSphere x))) ∙ cong (a ∙_)
      (Invert.reflects (suc i + n) Z (λ s → sym a ∙ f s) (lCancel a) x ∙ same _) ∙ turn a (f x)
      where
      a : L
      a = f (ptSn m)

    sign : (f : S₊ m → L) (k : ℕ) (x : S₊ m) → f (-S^ k x) ≡ f x
    sign f zero x = refl
    sign f (suc k) x = fixed f (-S^ k x) ∙ sign f k x

    commute : (f : S₊ m → L) (x y : S₊ n) → f (x ⌣S y) ≡ f (y ⌣S x)
    commute f x y = cong f (comm⌣S x y
      ∙ cong (λ p → subst S₊ p (-S^ (n · n) (y ⌣S x))) (isSetℕ _ _ (+-comm n n) refl)
      ∙ transportRefl _) ∙ sign f (n · n) (y ⌣S x)

  private
    b = ptSn n
  module Axes (f : S₊ n → S₊ n → L) (z : L)
     (l : (x : S₊ n) → z ≡ f x b) (r : (y : S₊ n) → z ≡ f b y) where
    private
      -- A constant correction makes the two paths agree at the origin.
      r′ : (y : S₊ n) → z ≡ f b y
      r′ y = l b ∙ sym (r b) ∙ r y

      corner : l b ≡ r′ b
      corner = rUnit _ ∙ cong (l b ∙_) (sym (lCancel (r b)))

      out : S₊∙ n ⋀ S₊∙ n → L
      out (P.inl tt) = z
      out (P.inr (x , y)) = f x y
      out (P.push (P.inl x) i) = l x i
      out (P.push (P.inr y) i) = r′ y i
      out (P.push (P.push tt j) i) = corner j i

      e = SphereSmashIso n n
    abstract
      swap : (x y : S₊ n) → f x y ≡ f y x
      swap x y = cong out (sym (Iso.ret e (P.inr (x , y))))
        ∙ commute (out ∘ Iso.inv e) x y ∙ cong out (Iso.ret e (P.inr (y , x)))
