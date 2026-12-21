{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadDifference where

-- Read the adjoint of the Whitehead square on a sphere product.
-- The constant c accounts for the paths at the ends of the join.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; ptSn; invSphere; σ-invSphere)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; _⌣S_; IdL⌣S; IdR⌣S)
open import Cubical.HITs.Join using (inl; inr; push)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre)

private
  abstract
    right : {A : Type₀} {a : A} (u v : a ≡ a) → (u ∙ v) ∙ sym v ≡ u
    right u v = sym (assoc u v (sym v)) ∙ cong (u ∙_) (rCancel v) ∙ sym (rUnit u)

    natural : {A B : Type₀} (f g : A → B) (h : (x : A) → f x ≡ g x)
      {u v : A} (p : u ≡ v) → cong f p ∙ h v ≡ h u ∙ cong g p
    natural f g h {u} = J (λ v p → cong f p ∙ h v ≡ h u ∙ cong g p)
      (sym (lUnit _) ∙ rUnit _)

module At (k : ℕ) where
  n = suc k
  X = S₊∙ n
  Y = S₊∙ (suc n)
  L = pt Y ≡ pt Y
  W = [_∣_] {n = n} {m = n} (idfun∙ Y) (idfun∙ Y)
  pre = [_∣_]-pre {n = n} {m = n} (idfun∙ Y) (idfun∙ Y)
  w = Ω→ W ∘∙ toSuspPointed (S₊∙ (n + n))
  b = pt X
  σ : S₊ n → L
  σ = σS

  private
    J₀ = IsoSphereJoin n n
    h : (z : _) → fst W (Iso.fun J₀ z) ≡ fst pre z
    h z = cong (fst pre) (Iso.ret J₀ z)

    l : S₊ n → L
    l x = h (inl x)
    r : S₊ n → L
    r y = h (inr y)

    opaque
      base : σ b ≡ refl
      base = snd (toSuspPointed X)

      edge : (x y : S₊ n) →
        fst w (x ⌣S y) ∙ r y ≡ l x ∙ σ y ∙ σ x
      edge x y = cong (_∙ r y)
        (cong (λ p → sym p ∙∙ cong (fst W) (σS (x ⌣S y)) ∙∙ p) (sym (rUnit refl))
          ∙ sym (rUnit _))
        ∙ natural (fst W ∘ Iso.fun J₀) (fst pre) h (push x y)
        ∙ cong (l x ∙_) (cong₂ _∙_ (sym (rUnit _)) (sym (rUnit _)))

      left : (x : S₊ n) → l x ≡ r b ∙ sym (σ x)
      left x = sym (right (l x) (σ x)) ∙ cong (_∙ sym (σ x))
        (cong (l x ∙_) (lUnit _ ∙ cong (_∙ σ x) (sym base))
          ∙ sym (edge x b) ∙ cong (_∙ r b) (cong (fst w) (IdL⌣S x) ∙ snd w)
          ∙ sym (lUnit _))

      back : (y : S₊ n) → r y ≡ r b ∙ σ y
      back y = lUnit _ ∙ cong (_∙ r y) (sym (cong (fst w) (IdR⌣S y) ∙ snd w))
        ∙ edge b y ∙ cong₂ _∙_ (left b ∙ cong (r b ∙_) (cong sym base) ∙ sym (rUnit _))
          (cong (σ y ∙_) base ∙ sym (rUnit _))

  c = r b
  word : S₊ n → S₊ n → L
  word a d = c ∙ σ a ∙ σ d

  opaque
    difference : (x y : S₊ n) →
      fst w (x ⌣S y) ∙ word y (invSphere x) ≡ word (invSphere x) y
    difference x y = cong (t ∙_) (assoc c (σ y) _ ∙ cong₂ _∙_ (sym (back y)) p)
      ∙ assoc t (r y) _ ∙ cong (_∙ sym (σ x)) (edge x y)
      ∙ sym (assoc (l x) _ _) ∙ cong (l x ∙_) (right (σ y) (σ x))
      ∙ cong (_∙ σ y) (left x ∙ cong (c ∙_) (sym p)) ∙ sym (assoc c _ _)
      where
      t : L
      t = fst w (_⌣S_ {n = n} {m = n} x y)
      p : σ (invSphere x) ≡ sym (σ x)
      p = σ-invSphere k x
