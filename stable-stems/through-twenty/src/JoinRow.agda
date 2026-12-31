{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinRow where

-- A join acts on entire nullhomotopies, including their two
-- boundary squares. The sphere coordinates are needed only to
-- interpret the resulting six ordinary maps in the stable range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua; ua→; ua-gluePath)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Join as J

private
  variable A B X Y C D : Type₀

open import TodaRow using (Fits; Row)
open import TrackDifference using (_∼_)
open Fits

moveAlong : {A B C D : Type₀} (f : B → A) (w : D → C) →
  (J.join→ f (idfun C) ∘ J.join→ (idfun B) w) ∼ (J.join→ (idfun A) w ∘ J.join→ f (idfun D))
moveAlong f w (J.inl x) = refl
moveAlong f w (J.inr y) = refl
moveAlong f w (J.push x y j) = refl

module Raw {A B Z : Type₀} (f : B → A) (p : Z → B) (pt : A) (u : (z : Z) → f (p z) ≡ pt) where
  move : (D : Type₀) (z : J.join Z D) →
    J.join→ f (idfun D) (J.join→ p (idfun D) z) ≡ J.join→ (λ _ → pt) (idfun D) z
  move D (J.inl x) i = J.inl (u x i)
  move D (J.inr y) = refl
  move D (J.push x y j) i = J.push (u x i) y j

  stop : (D : Type₀) (z : J.join Z D) → J.join→ (λ _ → pt) (idfun D) z ≡ J.inl pt
  stop D (J.inl x) = refl
  stop D (J.inr y) = sym (J.push pt y)
  stop D (J.push x y j) i = J.push pt y (j ∧ ~ i)

  row : (D : Type₀) (z : J.join Z D) →
    J.join→ f (idfun D) (J.join→ p (idfun D) z) ≡ J.inl pt
  row D z = move D z ∙ stop D z

  module By {C D : Type₀} (w : D → C) where
    act : Fits (J.join→ f (idfun C)) (J.join→ p (idfun C))
      (J.join→ f (idfun D)) (J.join→ p (idfun D))
      (J.join→ (idfun _) w) (J.join→ (idfun _) w) (J.join→ (idfun _) w)
      (moveAlong f w) (moveAlong p w)
    a act = J.inl pt
    d act = J.inl pt
    low act = row C
    high act = row D
    pole act = refl
    commutes act = funExt prove
      where
      prove : (z : J.join Z D) →
        cong (J.join→ f (idfun C)) (moveAlong p w z) ∙ moveAlong f w (J.join→ p (idfun D) z)
          ∙ cong (J.join→ (idfun A) w) (row D z) ∙ refl ≡ row C (J.join→ (idfun Z) w z)
      prove (J.inl x) = sym (sym (cong-∙ (J.join→ (idfun A) w) (move D (J.inl x)) (stop D (J.inl x)))
        ∙ rUnit _ ∙ lUnit _ ∙ lUnit _)
      prove (J.inr y) = sym (sym (cong-∙ (J.join→ (idfun A) w) (move D (J.inr y)) (stop D (J.inr y)))
        ∙ rUnit _ ∙ lUnit _ ∙ lUnit _)
      prove (J.push x y j) = sym (sym (cong-∙ (J.join→ (idfun A) w) (move D (J.push x y j)) (stop D (J.push x y j)))
        ∙ rUnit _ ∙ lUnit _ ∙ lUnit _)
abstract
    arrow : (e : A ≃ B) (d : X ≃ Y) (f : A → X) (g : B → Y) →
      ((x : A) → fst d (f x) ≡ g (fst e x)) →
      PathP (λ i → ua e i → ua d i) f g
    arrow e d f g h = ua→ {e = e} {B = λ i → ua d i} {f₀ = f} {f₁ = g}
      (λ x → ua-gluePath d (h x))

open Row
module With {A B C : Type₀} (a : A) (b : B)
    (d : A → A) (f : B → A) (g : C → B) (e : C → C)
    (t : (d ∘ f) ∼ (λ _ → a)) (u : (f ∘ g) ∼ (λ _ → a)) (v : (g ∘ e) ∼ (λ _ → b))
    (n m : ℕ) (w : S₊ m → S₊ n) where

    raw : Row
      (J.join→ d (idfun _)) (J.join→ f (idfun _)) (J.join→ g (idfun _)) (J.join→ e (idfun _))
      (J.join→ d (idfun _)) (J.join→ f (idfun _)) (J.join→ g (idfun _)) (J.join→ e (idfun _))
      (J.join→ (idfun _) w) (J.join→ (idfun _) w) (J.join→ (idfun _) w)
      (J.join→ (idfun _) w) (J.join→ (idfun _) w)
    first raw = moveAlong d w
    second raw = moveAlong f w
    third raw = moveAlong g w
    last raw = moveAlong e w
    left raw = Raw.By.act d f a t w
    center raw = Raw.By.act f g a u w
    right raw = Raw.By.act g e b v w
