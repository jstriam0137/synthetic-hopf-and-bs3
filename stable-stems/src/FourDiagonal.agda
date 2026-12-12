{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourDiagonal where

-- A four-variable family over S⁷ splits on the diagonal into its four
-- one-variable restrictions, with three copies of the constant term.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; assoc)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

X = S₊ 7
o = ptSn 7
Y = S₊ 15
B = Ω (S₊∙ 16)
L = typ B
Family = X → X → X → X → Y → L

private
  module Axes {P Q : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ P) (g : S₊∙ (suc n) →∙ Q) where
    D = P ×∙ Q
    left right : S₊∙ (suc n) →∙ D
    left = (λ x → fst f x , pt Q) , (λ i → snd f i , pt Q)
    right = (λ x → pt P , fst g x) , (λ i → pt P , snd g i)
    a : D →∙ P
    a = fst , refl
    b : D →∙ Q
    b = snd , refl

    total = ∙Π left right
    first : a ∘∙ total ≡ f
    first = ∙Π∘∙ n left right a ∙ cong₂ ∙Π p q ∙ ∙Π-rUnit f
      where
      p : a ∘∙ left ≡ f
      p i = fst f , rUnit (snd f) (~ i)
      q : a ∘∙ right ≡ const∙ _ _
      q i = (λ _ → pt P) , rUnit refl (~ i)
    second : b ∘∙ total ≡ g
    second = ∙Π∘∙ n left right b ∙ cong₂ ∙Π p q ∙ ∙Π-lUnit g
      where
      p : b ∘∙ left ≡ const∙ _ _
      p i = (λ _ → pt Q) , rUnit refl (~ i)
      q : b ∘∙ right ≡ g
      q i = fst g , rUnit (snd g) (~ i)

    abstract
      value : (h : D →∙ B) → (z : S₊ (suc n)) →
        fst h (fst f z , fst g z) ≡ fst (∙Π (h ∘∙ left) (h ∘∙ right)) z
      value h z = cong (fst h) (λ i → fst (first (~ i)) z , fst (second (~ i)) z)
        ∙ cong (λ u → fst u z) (∙Π∘∙ n left right h)

  abstract
    pointwise : (n : ℕ) (f g : S₊∙ (suc n) →∙ B) (x : S₊ (suc n)) →
      fst f x ∙ fst g x ≡ fst (∙Π f g) x
    pointwise n f g x = let h = isHomogeneousPath _ _ in
      Axes.value n f g ((λ z → fst z ∙ snd z) , sym (rUnit refl)) x
        ∙ cong (λ u → fst u x) (cong₂ ∙Π
          (→∙Homogeneous≡ h (funExt λ y → sym (rUnit (fst f y))))
          (→∙Homogeneous≡ h (funExt λ y → sym (lUnit (fst g y)))))

    split : (f : X → X → L) (x : X) →
      f x x ∙ sym (f o o) ≡ (f x o ∙ sym (f o o)) ∙ (f o x ∙ sym (f o o))
    split f x = let h = (λ z → f (fst z) (snd z) ∙ sym (f o o)) , rCancel (f o o)
                    u = idfun∙ (S₊∙ 7)
      in Axes.value 6 u u h x ∙ sym (pointwise 6 (h ∘∙ Axes.left 6 u u) (h ∘∙ Axes.right 6 u u) x)

    commute : (f g : X → Y → L) →
      T.∥ ((z : X) (x : Y) → f z x ∙ g z x ≡ g z x ∙ f z x) ∥₁
    commute f g = T.map2 (λ p q z x → let
      a = f z , p z
      b = g z , q z
      in pointwise 14 a b x ∙ cong (λ u → fst u x) (∙Π-comm a b) ∙ sym (pointwise 14 b a x))
      (point f) (point g)
      where
      point : (u : X → Y → L) → T.∥ ((z : X) → u z (ptSn 15) ≡ refl) ∥₁
      point u = Dim.sphere 7 (λ z → u z (ptSn 15) ≡ refl)
        (λ z → isConnectedPath 8 (isConnectedSubtr 9 7 (isConnectedPathSⁿ 15 _ _)) _ _)

    cancel : (p e : L) → (p ∙ sym e) ∙ e ≡ p
    cancel p e = sym (assoc p (sym e) e) ∙ cong (p ∙_) (lCancel e) ∙ sym (rUnit p)

    binary : (f : X → X → Y → L) →
      T.∥ ((z : X) (x : Y) → f z z x ∙ f o o x ≡ f z o x ∙ f o z x) ∥₁
    binary f = T.map (λ swap z x → let
      e = f o o x
      a = f z o x
      b = f o z x
      c = f z z x
      in cong (_∙ e) (sym (cancel c e)
        ∙ cong (_∙ e) (split (λ s t → f s t x) z)
        ∙ sym (assoc (a ∙ sym e) (b ∙ sym e) e)
        ∙ cong ((a ∙ sym e) ∙_) (cancel b e)
        ∙ sym (assoc a (sym e) b)
        ∙ cong (a ∙_) (swap z x) ∙ assoc a b (sym e))
        ∙ cancel (a ∙ b) e) (commute (λ _ x → sym (f o o x)) (f o))

  middle : (a b e : L) → b ∙ e ≡ e ∙ b → (a ∙ b) ∙ e ∙ e ≡ (a ∙ e) ∙ b ∙ e
  middle a b e swap = assoc (a ∙ b) e e ∙ cong (_∙ e)
    (sym (assoc a b e) ∙ cong (a ∙_) swap ∙ assoc a e b) ∙ sym (assoc (a ∙ e) b e)

Law : Family → Type₀
Law f = (z : X) (x : Y) →
  f z z z z x ∙ f o o o o x ∙ (f o o o o x ∙ f o o o o x) ≡
  f z o o o x ∙ f o z o o x ∙ (f o o z o x ∙ f o o o z x)

abstract
  diagonal : (f : Family) → T.∥ Law f ∥₁
  diagonal f = T.rec T.squash₁ (λ top → T.rec T.squash₁ (λ left → T.map2 (λ right swap z x → let
    e = f o o o o x
    a = f z z o o x
    b = f o o z z x
    in assoc (f z z z z x) e (e ∙ e)
      ∙ cong (_∙ (e ∙ e)) (top z x)
      ∙ middle a b e (swap z x)
      ∙ cong₂ _∙_ (left z x) (right z x)
      ∙ sym (assoc (f z o o o x) (f o z o o x) (f o o z o x ∙ f o o o z x)))
      (binary (f o o)) (commute (λ z → f o o z z) (λ _ → f o o o o)))
      (binary (λ z w → f z w o o))) (binary (λ z w → f z z w w))
