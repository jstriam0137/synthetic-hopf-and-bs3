{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JoinConjugate where

-- Degree of a join map, expressed by its effect on maps into arbitrary
-- loop spaces. Normalize the two axes, then use the two input formulas
-- separately on the loops represented by the joining paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Join using (join; join∙; join→; inl; inr; push)
open import Cubical.Foundations.Path using (sym≡cong-sym)

turn : {X : Type₀} {e : X} → ℕ → (e ≡ e) → e ≡ e
turn zero u = u
turn (suc n) u = sym (turn n u)

Scales : (A : Pointed₀) → (typ A → typ A) → ℕ → Type₁
Scales A d n = {X : Type₀} {e : X} (f : typ A → e ≡ e) → f (pt A) ≡ refl →
  (x : typ A) → f (d x) ≡ turn n (f x)

private
  neutral : {X : Type₀} {e : X} (n : ℕ) → refl {x = e} ≡ turn n refl
  neutral zero = refl
  neutral (suc n) = cong sym (neutral n)

  diagonal : {X : Type₀} {e : X} (n : ℕ) (q : Path (e ≡ e) refl refl) →
    PathP (λ i → neutral {e = e} n i ≡ neutral n i) (turn n q) (cong (turn n) q)
  diagonal zero q = refl
  diagonal {e = e} (suc n) q =
    _◁_ {A = λ i → cong sym (neutral {e = e} n) i ≡ cong sym (neutral n) i}
      (sym≡cong-sym (turn n q)) (λ i → cong sym (diagonal n q i))

  module Normal (A B : Pointed₀) {X : Type₀} {e : X}
    (f : join (typ A) (typ B) → e ≡ e) (p : f (inl (pt A)) ≡ refl) where
    a₀ = pt A
    b₀ = pt B
    q : (a : typ A) (b : typ B) → f (inl a) ≡ f (inr b)
    q a b = cong f (push a b)
    right : (b : typ B) → f (inr b) ≡ refl
    right b = sym (q a₀ b) ∙ p
    left : (a : typ A) → f (inl a) ≡ refl
    left a = q a b₀ ∙ right b₀

    loop : typ A → typ B → Path (e ≡ e) refl refl
    loop a b = sym (left a) ∙∙ q a b ∙∙ right b

    back : (b : typ B) → q a₀ b ∙ right b ≡ p
    back b = assoc (q a₀ b) _ _ ∙ cong (_∙ p) (rCancel (q a₀ b)) ∙ sym (lUnit p)

    at-left : (b : typ B) → loop a₀ b ≡ refl
    at-left b = doubleCompPath≡compPath _ _ _ ∙ cong₂ _∙_ (cong sym (back b₀)) (back b) ∙ lCancel p
    at-right : (a : typ A) → loop a b₀ ≡ refl
    at-right a = doubleCompPath≡compPath _ _ _ ∙ lCancel (left a)

    straight : join (typ A) (typ B) → e ≡ e
    straight (inl _) = refl
    straight (inr _) = refl
    straight (push a b i) = loop a b i

    change : (z : join (typ A) (typ B)) → f z ≡ straight z
    change (inl a) = left a
    change (inr b) = right b
    change (push a b j) i = doubleCompPath-filler (sym (left a)) (q a b) (right b) i j

    module Apply (d : typ A → typ A) (h : typ B → typ B) (n : ℕ)
      (first : Scales A d n) (second : Scales B h 1) where
      both : (a : typ A) (b : typ B) → loop (d a) (h b) ≡ turn (suc n) (loop a b)
      both a b = second (loop (d a)) (at-right (d a)) b
        ∙ cong sym (first (λ v → loop v b) (at-left b) a)

      act : (z : join (typ A) (typ B)) → straight (join→ d h z) ≡ turn (suc n) (straight z)
      act (inl _) = neutral (suc n)
      act (inr _) = neutral (suc n)
      act (push a b j) i =
        (_◁_ {A = λ l → neutral {e = e} (suc n) l ≡ neutral (suc n) l}
          (both a b) (diagonal (suc n) (loop a b))) i j

abstract
  combine : (A B : Pointed₀) (d : typ A → typ A) (h : typ B → typ B) (n : ℕ)
    → Scales A d n → Scales B h 1 → Scales (join∙ A B) (join→ d h) (suc n)
  combine A B d h n first second f p z = N.change (join→ d h z)
    ∙ N.Apply.act d h n first second z ∙ cong (turn (suc n)) (sym (N.change z))
    where
    module N = Normal A B f p
