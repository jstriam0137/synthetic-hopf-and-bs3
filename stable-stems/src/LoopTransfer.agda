{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
import LoopTriangles as T
import NormalizedAction as N
import SyntheticGeometry.BS3.LoopMultiplication as L

private
  back : ∀ {ℓ ℓ'} {A : Type ℓ} {x y : A}
    (P : (z : A) → z ≡ y → Type ℓ') → P y refl → (p : x ≡ y) → P x p
  back P base p = J (λ z q → P z (sym q)) base (sym p)

  natural : ∀ {ℓ} {U : Type ℓ} (f : U → U) (h : (x : U) → f x ≡ x)
    (x : U) → cong f (h x) ≡ h (f x)
  natural f h x = invEq (congEquiv (compPathrEquiv (h x)))
    (Square→compPath (λ i → h (h x i)))

module On {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB) (e : X ≃∙ Ω B) where
  private
    U = typ X
    V = typ (Ω B)
    E = fst e
    t = fst E
    d = invEq E
    o = pt X
    m = L.multiply B X e
    l = L.unit-left B X e
    r = L.unit-right B X e
    a = L.associator B X e
    module Q = N.Normalize U o m l r

    push : {x : U} {v : V} (p : v ≡ t x) →
      cong t (cong d p ∙ retEq E x) ≡ secEq E v ∙ p
    push {x} = back (λ v p → cong t (cong d p ∙ retEq E x) ≡ secEq E v ∙ p)
      (cong (cong t) (sym (lUnit _)) ∙ sym (commPathIsEq (snd E) x) ∙ rUnit _)

    pull : (v : V) → retEq E (d v) ≡ cong d (secEq E v)
    pull v = invEq (congEquiv (congEquiv E))
      (sym (commPathIsEq (snd E) (d v)) ∙ sym (natural (λ x → t (d x)) (secEq E) v))

    kl : {k : V} → k ≡ refl → (x : V) → k ∙ x ≡ x
    kl p x = cong (_∙ x) p ∙ sym (lUnit x)
    kr : {k : V} → k ≡ refl → (x : V) → x ∙ k ≡ x
    kr p x = cong (x ∙_) p ∙ sym (rUnit x)
    step : (p q s : V) {v w : V} → v ≡ q ∙ s → w ≡ p ∙ q → p ∙ v ≡ w ∙ s
    step p q s u v = cong (p ∙_) u ∙ assoc p q s ∙ cong (_∙ s) (sym v)

    trim : (p q s : V) {v w : V} (u : v ≡ q ∙ s) (h : w ≡ p ∙ q)
      {z : V} (r : p ∙ q ≡ z) →
      step p q s u h ∙ cong (_∙ s) (h ∙ r)
      ≡ cong (p ∙_) u ∙ assoc p q s ∙ cong (_∙ s) r
    trim p q s u h r = back (λ w h →
      step p q s u h ∙ cong (_∙ s) (h ∙ r)
      ≡ cong (p ∙_) u ∙ assoc p q s ∙ cong (_∙ s) r)
      (cong₂ _∙_ (cong (cong (p ∙_) u ∙_) (sym (rUnit _)))
        (cong (cong (_∙ s)) (sym (lUnit _))) ∙ sym (assoc _ _ _)) h

    lm : {k : V} (p : k ≡ refl) (x y : V) →
      assoc x k y ∙ cong (_∙ y) (kr p x) ≡ cong (x ∙_) (kl p y)
    lm p x y = back (λ k p →
      assoc x k y ∙ cong (_∙ y) (kr p x) ≡ cong (x ∙_) (kl p y))
      (cong (λ q → assoc x refl y ∙ cong (_∙ y) q) (sym (lUnit _))
       ∙ T.middle x y ∙ cong (cong (x ∙_)) (lUnit _)) p

    ll : {k : V} (p : k ≡ refl) (x y : V) →
      assoc k x y ∙ cong (_∙ y) (kl p x) ≡ kl p (x ∙ y)
    ll p x y = back (λ k p →
      assoc k x y ∙ cong (_∙ y) (kl p x) ≡ kl p (x ∙ y))
      (cong (λ q → assoc refl x y ∙ cong (_∙ y) q) (sym (lUnit _))
       ∙ T.left x y ∙ lUnit _) p

    left-nat : {q s : V} (u : q ≡ s) →
      cong (t o ∙_) u ∙ kl (snd e) s ≡ kl (snd e) q ∙ u
    left-nat u = Square→compPath (λ i → kl (snd e) (u i))

  abstract
    middle : Q.Middle a
    middle x y =
      let p = t x
          q = t y
          u = secEq E (t o ∙ q)
          h = secEq E (p ∙ t o)
      in cong (a x o y ∙_) (cong (λ v → cong d (cong (_∙ q) v)) (push {x = x} (kr (snd e) p)))
       ∙ sym (cong-∙ d (step p (t o) q u h) (cong (_∙ q) (h ∙ kr (snd e) p)))
       ∙ cong (cong d) (trim p (t o) q u h (kr (snd e) p)
          ∙ cong (cong (p ∙_) u ∙_) (lm (snd e) p q)
          ∙ sym (cong-∙ (p ∙_) u (kl (snd e) q))
          ∙ cong (cong (p ∙_)) (sym (push {x = y} (kl (snd e) q))))

    left : Q.Left a
    left x y =
      let p = t x
          q = t y
          u = secEq E (p ∙ q)
          h = secEq E (t o ∙ p)
      in cong (a o x y ∙_) (cong (λ v → cong d (cong (_∙ q) v)) (push {x = x} (kl (snd e) p)))
       ∙ sym (cong-∙ d (step (t o) p q u h) (cong (_∙ q) (h ∙ kl (snd e) p)))
       ∙ cong (cong d) (trim (t o) p q u h (kl (snd e) p)
          ∙ cong (cong (t o ∙_) u ∙_) (ll (snd e) p q)
          ∙ left-nat u)
       ∙ cong-∙ d (kl (snd e) (t (m x y))) u
       ∙ cong (cong d (kl (snd e) (t (m x y))) ∙_) (sym (pull (p ∙ q)))
