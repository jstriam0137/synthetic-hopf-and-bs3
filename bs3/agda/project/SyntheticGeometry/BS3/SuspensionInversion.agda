{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.SuspensionInversion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (sym≡cong-sym; compPath→Square)
open import Cubical.HITs.Susp

private
  variable ℓA ℓB : Level

at-poles : {B : Type ℓB} {b : B} {x y : b ≡ b}
  (north-path : x ≡ refl) (south-path : y ≡ refl) (p : x ≡ y)
  → sym p ∙ (north-path ∙ sym (cong sym south-path))
    ≡ (south-path ∙ sym (cong sym north-path)) ∙ cong sym p
at-poles {b = b} {y = y} n s p =
  J (λ x q → (p : x ≡ y) → sym p ∙ (sym q ∙ sym (cong sym s))
    ≡ (s ∙ sym (cong sym (sym q))) ∙ cong sym p)
    (J (λ y q → (p : refl {x = b} ≡ y) → sym p ∙ (refl ∙ sym (cong sym (sym q)))
      ≡ (sym q ∙ sym (cong sym refl)) ∙ cong sym p)
      (λ p → cong (sym p ∙_) (sym (rUnit refl)) ∙ sym (rUnit (sym p))
        ∙ sym≡cong-sym p ∙ lUnit (cong sym p) ∙ cong (_∙ cong sym p) (rUnit refl))
      (sym s)) (sym n) p

module Based {A : Type ℓA} {B : Type ℓB} (a : A) (b : B)
  (f : Susp A → b ≡ b) (north-path : f north ≡ refl) where
  south-path : f south ≡ refl
  south-path = sym (cong f (merid a)) ∙ north-path

  suspension-inversion : (z : Susp A) → f (invSusp z) ≡ sym (f z)
  suspension-inversion north = south-path ∙ sym (cong sym north-path)
  suspension-inversion south = north-path ∙ sym (cong sym south-path)
  suspension-inversion (merid t i) j =
    compPath→Square (at-poles north-path south-path (cong f (merid t))) i j

private
  mirror-boundary : {X : Type ℓA} {Y : Type ℓB} {b c : Y}
    (f : X → b ≡ c) {x y : X} (p : x ≡ y)
    → PathP (λ i → f (p (~ i)) ∙ sym (f y) ≡ f x ∙ sym (f (p i)))
        (rCancel (f y) ∙ sym (rCancel (f x))) refl
  mirror-boundary f {x = x} = J (λ y p → PathP
    (λ i → f (p (~ i)) ∙ sym (f y) ≡ f x ∙ sym (f (p i)))
    (rCancel (f y) ∙ sym (rCancel (f x))) refl) (rCancel (rCancel (f x)))

module Stable (A : Type ℓA) where
  boundary : (x : Susp A)
    → merid (invSusp x) ∙ sym (merid south) ≡ merid north ∙ sym (merid x)
  boundary north = rCancel (merid south) ∙ sym (rCancel (merid north))
  boundary south = refl
  boundary (merid a i) = mirror-boundary merid (merid a) i

  stable-flip : (x : Susp (Susp A)) → suspFun invSusp x ≡ invSusp x
  stable-flip north = merid north
  stable-flip south = sym (merid south)
  stable-flip (merid x i) j = compPath→Square (boundary x) i j

  negative-identity : (x : Susp (Susp A)) → invSusp (suspFun invSusp x) ≡ x
  negative-identity x = cong invSusp (stable-flip x) ∙ invSusp² x
