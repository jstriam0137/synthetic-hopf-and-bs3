{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.SquareReadback where
open import Cubical.Foundations.Prelude

replace : ∀ {ℓ} {X : Type ℓ} {x y z w : X}
  (p q : x ≡ y) (r : y ≡ z) (s : x ≡ w) (t u : w ≡ z)
  → p ≡ q → q ∙ r ≡ s ∙ t → t ≡ u → p ∙ r ≡ s ∙ u
replace p q r s t u first square last =
  cong (_∙ r) first ∙ square ∙ cong (s ∙_) last

map-left : ∀ {ℓA ℓB} {A : Type ℓA} {B : Type ℓB} (f : A → B)
  {x y : A} {z : B} (t : z ≡ f x) (p q : x ≡ y)
  → p ≡ q → t ∙ cong f p ≡ t ∙ cong f q
map-left f t p q same = cong (t ∙_) (cong (cong f) same)
