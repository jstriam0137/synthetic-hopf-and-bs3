{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AssociativeWordBarSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base

-- The bar differential sums all adjacent merges in a word. A
-- locally finite associative multiplication suffices for square-zero.
module At (A : Type₀) (terms : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +Comm; +Assoc; +IdL; +IdR)
  G = V .fst
  C = List A → G
  sum : (A → G) → List A → G
  sum f [] = 0g
  sum f (x ∷ xs) = f x + sum f xs
  mul : A → A → (A → G) → G
  mul x y h = sum h (terms x y)
  Associative = ∀ x y z h → mul x y (λ a → mul a z h) ≡ mul y z (λ a → mul x a h)
  prefix : A → C → C
  prefix x f ys = f (x ∷ ys)
  left : A → C → C
  left x f [] = 0g
  left x f (y ∷ ys) = mul x y (λ a → f (a ∷ ys))
  inner : C → A → C
  inner f x [] = 0g
  inner f x (y ∷ ys) = mul x y (λ a → f (a ∷ ys)) + inner (prefix x f) y ys
  d : C → C
  d f [] = 0g
  d f (x ∷ xs) = inner f x xs
  front : ∀ f x ys → d f (x ∷ ys) ≡ left x f ys + d (prefix x f) ys
  front f x [] = sym (+IdL 0g)
  front f x (y ∷ ys) = refl

  private
    shuffle : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc _ _ _) ∙ cong (w +_) (+Assoc _ _ _ ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc _ _ _)) ∙ +Assoc _ _ _
  sum-zero : ∀ xs → sum (λ _ → 0g) xs ≡ 0g
  sum-zero [] = refl
  sum-zero (x ∷ xs) = +IdL _ ∙ sum-zero xs
  sum-add : ∀ f g xs → sum (λ a → f a + g a) xs ≡ sum f xs + sum g xs
  sum-add f g [] = sym (+IdL 0g)
  sum-add f g (x ∷ xs) = cong ((f x + g x) +_) (sum-add f g xs) ∙ shuffle _ _ _ _
  private
    inner-add : ∀ f g x ys → inner (λ t → f t + g t) x ys ≡ inner f x ys + inner g x ys
    inner-add f g x [] = sym (+IdL 0g)
    inner-add f g x (y ∷ ys) = cong₂ _+_ (sum-add (λ a → f (a ∷ ys)) (λ a → g (a ∷ ys)) (terms x y))
      (inner-add (prefix x f) (prefix x g) y ys) ∙ shuffle _ _ _ _
    inner-zero : ∀ x ys → inner (λ _ → 0g) x ys ≡ 0g
    inner-zero x [] = refl
    inner-zero x (y ∷ ys) = cong₂ _+_ (sum-zero (terms x y)) (inner-zero y ys) ∙ +IdL 0g
  d-add : ∀ f g ys → d (λ t → f t + g t) ys ≡ d f ys + d g ys
  d-add f g [] = sym (+IdL 0g)
  d-add f g (x ∷ xs) = inner-add f g x xs
  d-zero : ∀ xs → d (λ _ → 0g) xs ≡ 0g
  d-zero [] = refl
  d-zero (x ∷ xs) = inner-zero x xs
  private
    sum-d : ∀ (f : A → C) (xs ys : List A)
      → sum (λ a → d (f a) ys) xs ≡ d (λ t → sum (λ a → f a t) xs) ys
    sum-d f [] ys = sym (d-zero ys)
    sum-d f (a ∷ xs) ys = cong (d (f a) ys +_) (sum-d f xs ys) ∙ sym (d-add (f a) (λ t → sum (λ b → f b t) xs) ys)

  module Law (assoc : Associative) where
    private
      reassociate : ∀ x y f zs → mul x y (λ a → left a f zs) ≡ left y (left x f) zs
      reassociate x y f [] = sum-zero (terms x y)
      reassociate x y f (z ∷ zs) = assoc x y z (λ a → f (a ∷ zs))
      commute : ∀ x f ys → left x (d f) ys ≡ d (left x f) ys
      commute x f [] = refl
      commute x f (y ∷ ys) =
        cong (mul x y) (funExt (λ a → front f a ys))
        ∙ sum-add (λ a → left a f ys) (λ a → d (prefix a f) ys) (terms x y)
        ∙ cong₂ _+_ (reassociate x y f ys) (sum-d (λ a → prefix a f) (terms x y) ys)
        ∙ sym (front (left x f) y ys)

    square : ∀ f ys → d (d f) ys ≡ 0g
    square f [] = refl
    square f (x ∷ ys) = front (d f) x ys
      ∙ cong (left x (d f) ys +_)
        (cong (λ g → d g ys) (funExt (front f x))
         ∙ d-add (left x f) (d (prefix x f)) ys
         ∙ cong (d (left x f) ys +_) (square (prefix x f) ys) ∙ +IdR _)
      ∙ cong (_+ d (left x f) ys) (commute x f ys) ∙ twice _
