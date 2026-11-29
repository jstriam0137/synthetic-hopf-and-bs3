{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.NormalizerAction where

-- The Weyl action of the selected, original Cayley--Dickson product.
-- Every equation retains the actual join edges; mixed wall pasting is
-- stated with its full dependent path, exactly as in the original API.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
import Cubical.HITs.Join as J
import Cubical.HITs.Sn.Properties as Sn
open import SyntheticGeometry.BS3.Selected.HopfStage
  using (C; C-point; multiply; conjugate; negative; conjugate-product;
    negative-identity; unit-left; unit-right; factor-negative;
    QuaternionicSpace; quaternionic-multiply)
import SyntheticGeometry.BS3.Selected.HopfStage as H

private
  variable ℓA ℓB ℓU ℓV ℓP ℓQ : Level

reverse : {A : Type ℓA} {B : Type ℓB} {U : Type ℓU} {V : Type ℓV}
  → (A → V) → (B → U) → J.join A B → J.join U V
reverse f g (J.inl a) = J.inr (f a)
reverse f g (J.inr b) = J.inl (g b)
reverse f g (J.push a b i) = J.push (g b) (f a) (~ i)

edge : {A : Type ℓA} {B : Type ℓB} {U : Type ℓU} {V : Type ℓV}
  (f : A → V) (g : B → U) (a : A) (b : B)
  → cong (reverse f g) (J.push a b) ≡ sym (J.push (g b) (f a))
edge f g a b = refl

reroute : {A : Type ℓA} {B : Type ℓB} {U : Type ℓU} {V : Type ℓV}
  {f f′ : A → V} {g g′ : B → U}
  → ((a : A) → f a ≡ f′ a) → ((b : B) → g b ≡ g′ b)
  → (x : J.join A B) → reverse f g x ≡ reverse f′ g′ x
reroute p q (J.inl a) = cong J.inr (p a)
reroute p q (J.inr b) = cong J.inl (q b)
reroute p q (J.push a b i) j = J.push (q b j) (p a j) (~ i)

reverse-diagonal : {A : Type ℓA} {B : Type ℓB} {U : Type ℓU} {V : Type ℓV}
  {P : Type ℓP} {Q : Type ℓQ} (f : A → U) (g : B → V) (h : U → Q) (k : V → P)
  → (x : J.join A B) → reverse h k (J.join→ f g x) ≡ reverse (h ∘ f) (k ∘ g) x
reverse-diagonal f g h k (J.inl a) = refl
reverse-diagonal f g h k (J.inr b) = refl
reverse-diagonal f g h k (J.push a b i) = refl

diagonal-reverse : {A : Type ℓA} {B : Type ℓB} {U : Type ℓU} {V : Type ℓV}
  {P : Type ℓP} {Q : Type ℓQ} (f : A → V) (g : B → U) (h : U → P) (k : V → Q)
  → (x : J.join A B) → J.join→ h k (reverse f g x) ≡ reverse (k ∘ f) (h ∘ g) x
diagonal-reverse f g h k (J.inl a) = refl
diagonal-reverse f g h k (J.inr b) = refl
diagonal-reverse f g h k (J.push a b i) = refl

reverse-both : {A : Type ℓA} {B : Type ℓB} {U : Type ℓU} {V : Type ℓV}
  {P : Type ℓP} {Q : Type ℓQ} (f : A → V) (g : B → U) (h : U → Q) (k : V → P)
  → (x : J.join A B) → reverse h k (reverse f g x) ≡ J.join→ (k ∘ f) (h ∘ g) x
reverse-both f g h k (J.inl a) = refl
reverse-both f g h k (J.inr b) = refl
reverse-both f g h k (J.push a b i) = refl

weyl bare : QuaternionicSpace → QuaternionicSpace
weyl = reverse conjugate (negative ∘ conjugate)
bare = reverse conjugate conjugate
weyl-bare : (x : QuaternionicSpace) → weyl x ≡ bare x
weyl-bare = reroute (λ _ → refl) (λ y → negative-identity (conjugate y))

j : QuaternionicSpace
j = J.inr C-point

private
  right-j-raw : (x : QuaternionicSpace)
    → quaternionic-multiply x j
      ≡ reverse (λ c → multiply (conjugate c) C-point)
        (λ d → multiply (negative C-point) (conjugate d)) x
  right-j-raw (J.inl a) = refl
  right-j-raw (J.inr b) = refl
  right-j-raw (J.push a b i) = refl

weyl-is-right-j : (x : QuaternionicSpace) → quaternionic-multiply x j ≡ weyl x
weyl-is-right-j x = right-j-raw x ∙ reroute
  (λ c → unit-right (conjugate c))
  (λ d → cong (λ z → multiply z (conjugate d)) (negative-identity C-point)
    ∙ unit-left (conjugate d) ∙ sym (negative-identity (conjugate d))) x

private
  commute : (a b : C) → multiply a b ≡ multiply b a
  commute a b = cong H.decode (Sn.commS¹ (H.encode a) (H.encode b))
  conjugate-involutive = H.Quaternionic.conjugate-involutive
  conjugate-ordered : (a b : C)
    → conjugate (multiply a b) ≡ multiply (conjugate a) (conjugate b)
  conjugate-ordered a b = conjugate-product a b ∙ commute (conjugate b) (conjugate a)
  real-first : (a c : C)
    → conjugate (multiply a c) ≡ multiply (conjugate a) (conjugate c)
  real-first = conjugate-ordered
  real-second : (a d : C)
    → conjugate (multiply (conjugate a) d) ≡ multiply a (conjugate d)
  real-second a d = conjugate-ordered (conjugate a) d
    ∙ cong (λ z → multiply z (conjugate d)) (conjugate-involutive a)
  real-commutes : (a : C) (x : QuaternionicSpace)
    → bare (quaternionic-multiply (J.inl a) x) ≡ quaternionic-multiply (J.inl a) (bare x)
  real-commutes a (J.inl c) = cong J.inr (real-first a c)
  real-commutes a (J.inr d) = cong J.inl (real-second a d)
  real-commutes a (J.push c d i) j = J.push (real-second a d j) (real-first a c j) (~ i)
  imaginary-first : (b c : C)
    → conjugate (multiply c b) ≡ multiply (negative (conjugate c)) (conjugate b)
  imaginary-first b c = conjugate-ordered c b
    ∙ cong (λ z → multiply z (conjugate b)) (sym (negative-identity (conjugate c)))
  imaginary-second : (b d : C)
    → conjugate (multiply (negative d) (conjugate b)) ≡ multiply (conjugate d) b
  imaginary-second b d = cong conjugate
      (cong (λ z → multiply z (conjugate b)) (negative-identity d))
    ∙ conjugate-ordered d (conjugate b)
    ∙ cong (multiply (conjugate d)) (conjugate-involutive b)
  imaginary-commutes : (b : C) (x : QuaternionicSpace)
    → bare (quaternionic-multiply (J.inr b) x) ≡ quaternionic-multiply (J.inr b) (bare x)
  imaginary-commutes b (J.inl c) = cong J.inl (imaginary-first b c)
  imaginary-commutes b (J.inr d) = cong J.inr (imaginary-second b d)
  imaginary-commutes b (J.push c d i) j = J.push (imaginary-first b c j) (imaginary-second b d j) i

real-wall : (a : C) (x : QuaternionicSpace)
  → weyl (quaternionic-multiply (J.inl a) x) ≡ quaternionic-multiply (J.inl a) (weyl x)
real-wall a x = weyl-bare _ ∙ real-commutes a x
  ∙ sym (cong (quaternionic-multiply (J.inl a)) (weyl-bare x))
imaginary-wall : (b : C) (x : QuaternionicSpace)
  → weyl (quaternionic-multiply (J.inr b) x) ≡ quaternionic-multiply (J.inr b) (weyl x)
imaginary-wall b x = weyl-bare _ ∙ imaginary-commutes b x
  ∙ sym (cong (quaternionic-multiply (J.inr b)) (weyl-bare x))

private
  bare-circle : (c : C) (x : QuaternionicSpace)
    → bare (quaternionic-multiply x (J.inl c)) ≡ quaternionic-multiply (bare x) (J.inl (conjugate c))
  bare-circle c (J.inl a) = cong J.inr (conjugate-product a c)
  bare-circle c (J.inr b) = cong J.inl (conjugate-product c b)
  bare-circle c (J.push a b i) k = J.push (conjugate-product c b k) (conjugate-product a c k) (~ i)

circle-conjugation : (c : C) (x : QuaternionicSpace)
  → weyl (quaternionic-multiply x (J.inl c)) ≡ quaternionic-multiply (weyl x) (J.inl (conjugate c))
circle-conjugation c x = weyl-bare _ ∙ bare-circle c x
  ∙ cong (λ y → quaternionic-multiply y (J.inl (conjugate c))) (sym (weyl-bare x))

private
  square-first : (a : C)
    → negative (conjugate (conjugate a)) ≡ multiply a (negative C-point)
  square-first a = cong negative (conjugate-involutive a)
    ∙ cong negative (sym (unit-right a)) ∙ sym (factor-negative a C-point)
  square-second : (b : C)
    → conjugate (negative (conjugate b)) ≡ multiply (negative C-point) b
  square-second b = H.Quaternionic.commute (conjugate b)
    ∙ cong negative (conjugate-involutive b)
    ∙ cong negative (sym (unit-left b)) ∙ sym (H.Quaternionic.negative-left C-point b)

weyl-square : (x : QuaternionicSpace)
  → weyl (weyl x) ≡ quaternionic-multiply x (J.inl (negative C-point))
weyl-square (J.inl a) = cong J.inl (square-first a)
weyl-square (J.inr b) = cong J.inr (square-second b)
weyl-square (J.push a b i) k = J.push (square-first a k) (square-second b k) i

Wall : QuaternionicSpace → Type₀
Wall a = (x : QuaternionicSpace) → weyl (quaternionic-multiply a x) ≡ quaternionic-multiply a (weyl x)
paste-walls : ((a b : C) → PathP (λ i → Wall (J.push a b i)) (real-wall a) (imaginary-wall b))
  → (a : QuaternionicSpace) → Wall a
paste-walls mixed (J.inl a) = real-wall a
paste-walls mixed (J.inr b) = imaginary-wall b
paste-walls mixed (J.push a b i) = mixed a b i
