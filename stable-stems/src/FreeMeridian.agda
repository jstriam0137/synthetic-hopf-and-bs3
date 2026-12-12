{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeMeridian where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Homotopy.Connected
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr

module _ {ℓ : Level} {A : Type ℓ} where
  read : {a b c : A} (p : a ≡ b) (q : b ≡ c) {t : a ≡ c} → t ≡ p ∙ q →
    PathP (λ i → c ≡ p (~ i)) (sym q) (sym t)
  read p q {t} h = transport⁻ (PathP≡compPath (sym q) (sym p) (sym t))
    (sym (symDistr p q) ∙ cong sym (sym h))

  change : {a b c : A} (p : a ≡ b) (q : b ≡ c) {s : c ≡ b} (e : s ≡ sym q)
    {t : a ≡ c} (h : t ≡ p ∙ q) → sym (s ∙ sym p) ≡ t
  change p q {s} e h = symDistr s (sym p) ∙ cong (p ∙_) (cong sym e) ∙ sym h

  move : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    {x : b ≡ d} (f : x ≡ q ∙ r) {y : a ≡ c} (g : y ≡ p ∙ q) → p ∙ x ≡ y ∙ r
  move p q r f g = cong (p ∙_) f ∙ assoc p q r ∙ cong (_∙ r) (sym g)

  Goal : {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    {x : b ≡ d} (f : x ≡ q ∙ r) {y : a ≡ c} (g : y ≡ p ∙ q)
    {s : d ≡ c} (h : s ≡ sym r) {t : a ≡ d} (k : t ≡ y ∙ r) → Type ℓ
  Goal {d = d} p q r {x} f {y} g {s} h k =
    SquareP (λ _ i → d ≡ p (~ i)) (λ i → s ∙ read p q g i)
      (read p x (k ∙ sym (move p q r f g)))
      (cong sym (change q r h f)) (cong sym (change y r h k))

Center : ∀ {ℓ} {A : Type ℓ} (a : A) → Type ℓ
Center a = Goal (refl {x = a}) refl refl refl refl refl refl

abstract
  center : ∀ {ℓ} {A : Type ℓ} (a : A) → isConnected 3 (a ≡ a) → PT.∥ Center a ∥₁
  center a connected = Tr.rec PT.squash₁ (λ p → PT.∣ toPathP p ∣₁)
    (fst (isConnectedPath 1 (isConnectedPath 2 connected _ _) _ _))

private
  back : ∀ {ℓ ℓ'} {A : Type ℓ} {x y : A}
    (P : (z : A) → z ≡ y → Type ℓ') → P y refl → (p : x ≡ y) → P x p
  back P base p = J (λ z q → P z (sym q)) base (sym p)

  base : ∀ {ℓ} {A : Type ℓ} {a b c d : A} → Center a → (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) →
    Goal p q r refl refl refl refl
  base {A = A} u p q r =
    J (λ d r → Goal p q r refl refl refl refl)
      (J (λ c q → Goal p q refl refl refl refl refl)
        (J (λ b p → Goal p refl refl refl refl refl refl) u p) q) r

abstract
  prove : ∀ {ℓ} {A : Type ℓ} {a b c d : A} → Center a → (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    {x : b ≡ d} (f : x ≡ q ∙ r) {y : a ≡ c} (g : y ≡ p ∙ q)
    {s : d ≡ c} (h : s ≡ sym r) {t : a ≡ d} (k : t ≡ y ∙ r) → Goal p q r f g h k
  prove {a = a} {c = c} {d = d} u p q r f g h k =
    back (λ y g → ∀ {t : a ≡ d} (k : t ≡ y ∙ r) → Goal p q r f g h k)
      (λ k → back (λ _ k → Goal p q r f refl h k)
       (back (λ _ h → Goal p q r f refl h refl)
        (back (λ _ f → Goal p q r f refl refl refl) (base u p q r) f) h) k) g k
