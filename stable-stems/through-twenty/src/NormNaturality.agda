{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NormNaturality where

-- For a type with an involution, compare the square of a path
-- from a reflected point with the prescribed double-reflection path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
  using (Square→compPath; compPathl-cancel; compPathr-cancel; compPathl-isEquiv)
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
open import Cubical.Foundations.Equiv using (isEquiv; equivToIso; invEq; secEq)
open import Cubical.Foundations.Equiv.Properties using (isEquivCong)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Empty using (⊥)
import CancelTurns as D
open D using (_⊕_)

record Involution (X : Type₀) : Type₀ where
  constructor action
  field
    S : X → X
    d : (x : X) → S (S x) ≡ x
  norm : (x : X) → S x ≡ x → S (S x) ≡ x
  norm x p = cong S p ⊕ p
  Clear : X → Type₀
  Clear x = (p : S x ≡ x) → norm x p ≡ d x
  Witness : Type₀
  Witness = Σ[ x ∈ X ] Σ[ p ∈ S x ≡ x ] (norm x p ≡ d x → ⊥)

record Intertwines {X Y : Type₀} (A : Involution X) (B : Involution Y) (f : X → Y) : Type₀ where
  constructor compare
  private
    module A = Involution A
    module B = Involution B
  field
    e : (x : X) → B.S (f x) ≡ f (A.S x)
    c : (x : X) → Square (cong B.S (e x)) (cong f (sym (A.d x))) (B.d (f x)) (e (A.S x))

module Along {X Y : Type₀} {A : Involution X} {B : Involution Y} {f : X → Y}
  (w : Intertwines A B f) where
  private
    module A = Involution A
    module B = Involution B
    open Intertwines w

  send : (x : X) → A.S x ≡ x → B.S (f x) ≡ f x
  send x p = e x ⊕ cong f p

  private
    abstract
      formula : (x : X) (p : A.S x ≡ x) →
        B.norm (f x) (send x p) ≡
          (B.d (f x) ∙ sym (cong f (A.d x))) ∙ cong f (A.norm x p)
      formula x p =
        D.expose (cong B.S (send x p)) (send x p)
        ∙ cong (λ t → cong B.S t ∙ t) (D.expose (e x) (cong f p))
        ∙ cong (_∙ (e x ∙ cong f p)) (cong-∙ B.S (e x) (cong f p))
        ∙ shuffle u v (e x) z (e (A.S x)) t (Square→compPath (λ i → e (p i)))
        ∙ cong₂ _∙_ (sym (Square→compPath (c x)))
            (sym (cong-∙ f (cong A.S p) p) ∙ cong (cong f) (sym (D.expose _ _)))
        where
        u : B.S (B.S (f x)) ≡ B.S (f (A.S x))
        u = cong B.S (e x)
        v : B.S (f (A.S x)) ≡ B.S (f x)
        v = cong B.S (cong f p)
        z : f (A.S x) ≡ f x
        z = cong f p
        t : f (A.S (A.S x)) ≡ f (A.S x)
        t = cong f (cong A.S p)
        shuffle : {a b c d e g : Y} (u : a ≡ b) (v : b ≡ c) (l : c ≡ d)
          (z : d ≡ e) (h : b ≡ g) (t : g ≡ d) → v ∙ l ≡ h ∙ t →
          (u ∙ v) ∙ (l ∙ z) ≡ (u ∙ h) ∙ (t ∙ z)
        shuffle u v l z h t E = sym (assoc u v (l ∙ z))
          ∙ cong (u ∙_) (assoc v l z ∙ cong (_∙ z) E ∙ sym (assoc h t z))
          ∙ assoc u h (t ∙ z)

  abstract
    forward : (x : X) (p : A.S x ≡ x) → A.norm x p ≡ A.d x →
      B.norm (f x) (send x p) ≡ B.d (f x)
    forward x p r = formula x p ∙ cong ((B.d (f x) ∙ sym (cong f (A.d x))) ∙_) (cong (cong f) r)
      ∙ compPathr-cancel (cong f (A.d x)) (B.d (f x))

    backward : (x : X) (p : A.S x ≡ x) → B.norm (f x) (send x p) ≡ B.d (f x) →
      cong f (A.norm x p) ≡ cong f (A.d x)
    backward x p r = isoFunInjective (equivToIso (_ , compPathl-isEquiv
        (B.d (f x) ∙ sym (cong f (A.d x))))) _ _
      (sym (formula x p) ∙ r ∙ sym (compPathr-cancel (cong f (A.d x)) (B.d (f x))))

    reflect : isEquiv f → A.Witness → B.Witness
    reflect h (x , p , n) = f x , send x p , λ r → n
      (isoFunInjective (equivToIso (_ , isEquivCong (f , h))) _ _ (backward x p r))

    all : isEquiv f → ((x : X) → A.Clear x) → (y : Y) → B.Clear y
    all h k y = subst B.Clear (secEq (f , h) y) (step (invEq (f , h) y))
      where
      step : (x : X) → B.Clear (f x)
      step x q = subst (λ u → B.norm (f x) u ≡ B.d (f x)) base
        (forward x p (k x p))
        where
        i : isEquiv (cong {x = A.S x} {y = x} f)
        i = isEquivCong (f , h)
        p : A.S x ≡ x
        p = invEq (_ , i) (sym (e x) ∙ q)
        base : send x p ≡ q
        base = D.expose (e x) (cong f p)
          ∙ cong (e x ∙_) (secEq (_ , i) (sym (e x) ∙ q)) ∙ compPathl-cancel (e x) q
