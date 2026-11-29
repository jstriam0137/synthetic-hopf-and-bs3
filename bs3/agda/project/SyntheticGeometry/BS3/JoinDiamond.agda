{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.JoinDiamond where

-- The suspension diamond is the full two-dimensional cell used by the
-- Cayley--Dickson join multiplication.  Its meridian is an explicit cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
import Cubical.HITs.Join as Join
import Cubical.HITs.Susp as S

private
  variable ℓA ℓB ℓC ℓD : Level

module Shape (A : Type ℓA) (B : Type ℓB) where
  Diamond : A → A → B → B → Type (ℓ-max ℓA ℓB)
  Diamond a a' b b' = Join.push a b ∙ sym (Join.push a' b)
    ≡ Join.push a b' ∙ sym (Join.push a' b')
  vertical : (a a' : A) (b : B) → Diamond a a' b b
  vertical a a' b = refl
  horizontal : (a : A) (b b' : B) → Diamond a a b b'
  horizontal a b b' = rCancel (Join.push a b) ∙ sym (rCancel (Join.push a b'))
  square : (a a' : A) (b b' : B) → Diamond a a' b b'
    → Square (Join.push a b') (sym (Join.push a' b)) (Join.push a b) (sym (Join.push a' b'))
  square a a' b b' = compPath→Square

module Diagonal (A : Type ℓA) where
  open Shape A A
  twist : {a a' : A} (p : a ≡ a')
    → PathP (λ i → Diamond a' (p i) a (p i))
      (vertical a' a a) (horizontal a' a a')
  twist {a = a} = J (λ a' p → PathP (λ i → Diamond a' (p i) a (p i))
    (vertical a' a a) (horizontal a' a a')) (sym (rCancel (rCancel (Join.push a a))))

module Suspension (A : Type ℓA) where
  open Shape (S.Susp A) (S.Susp A)
  diamond : (s : S.Susp A) → Diamond S.south s S.north s
  diamond S.north = vertical S.south S.north S.north
  diamond S.south = horizontal S.south S.north S.south
  diamond (S.merid a i) = Diagonal.twist (S.Susp A) (S.merid a) i

module Image {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} {D : Type ℓD}
  (f : A → C) (g : B → D) where
  map : Join.join A B → Join.join C D
  map (Join.inl a) = Join.inl (f a)
  map (Join.inr b) = Join.inr (g b)
  map (Join.push a b i) = Join.push (f a) (g b) i
  diamond : (a a' : A) (b b' : B)
    → Shape.Diamond A B a a' b b'
    → Shape.Diamond C D (f a) (f a') (g b) (g b')
  diamond a a' b b' d = sym (cong-∙ map (Join.push a b) (sym (Join.push a' b)))
    ∙ cong (cong map) d ∙ cong-∙ map (Join.push a b') (sym (Join.push a' b'))
