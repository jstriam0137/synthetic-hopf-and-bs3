{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopProductComparison where

-- Below the connectivity of the wedge inclusion, the two axis
-- restrictions determine a loop-valued function on a product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected

private
  abstract
    right : {Y : Type₀} {y : Y} (p q : y ≡ y) → p ∙ sym q ≡ refl → p ≡ q
    right p q h = (rUnit _ ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc _ _ _)
      ∙ cong (_∙ q) h ∙ sym (lUnit _)

    left : {Y : Type₀} {y : Y} (p q : y ≡ y) → p ∙ sym q ∙ q ≡ p
    left p q = cong (p ∙_) (lCancel q) ∙ sym (rUnit p)

module On (A B : Pointed₀) (n : ℕ) (conn : isConnectedFun n (⋁↪ {A = A} {B = B}))
   {Z : Type₀} (z : Z) (level : isOfHLevel n (z ≡ z)) (f : typ A → typ B → z ≡ z) where
  private
    a = pt A
    b = pt B
    δ : typ A × typ B → z ≡ z
    δ (x , y) = (f x b ∙ sym (f a b) ∙ f a y) ∙ sym (f x y)

    l : (x : typ A) → refl ≡ δ (x , b)
    l x = sym (cong (_∙ sym (f x b)) (left (f x b) (f a b)) ∙ rCancel _)

    r : (y : typ B) → refl ≡ δ (a , y)
    r y = sym (cong (_∙ sym (f a y)) (assoc _ _ _ ∙ cong (_∙ f a y) (rCancel _) ∙ sym (lUnit _))
      ∙ rCancel _)

    axes : (x : A ⋁ B) → refl ≡ δ (⋁↪ {A = A} {B = B} x)
    axes (P.inl x) = l x
    axes (P.inr y) = l a ∙ sym (r b) ∙ r y
    axes (P.push tt i) = (rUnit (l a) ∙ cong (l a ∙_) (sym (lCancel (r b)))) i

    constant : (v : typ A × typ B) → refl ≡ δ v
    constant = Iso.inv (elim.isIsoPrecompose _ n
      (λ v → (refl ≡ δ v) , isOfHLevelPath n level _ _) conn) axes

  opaque
    expand : (x : typ A) (y : typ B) → f x b ∙ sym (f a b) ∙ f a y ≡ f x y
    expand x y = right _ _ (sym (constant (x , y)))

    compare : (x : typ A) (y : typ B) → f x y ≡ f a y → f x b ≡ f a b
    compare x y p = sym (left (f x b) (f a b)) ∙ assoc _ _ _
      ∙ cong (_∙ f a b) kill ∙ sym (lUnit _)
      where
      u : z ≡ z
      u = f x b ∙ sym (f a b)
      kill : u ≡ refl
      kill = sym (left u (sym (f a y))) ∙ assoc _ _ _
        ∙ cong (_∙ sym (f a y)) (sym (assoc _ _ _) ∙ expand x y ∙ p)
        ∙ rCancel (f a y)
