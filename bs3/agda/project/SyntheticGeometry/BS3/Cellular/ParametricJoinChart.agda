{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.ParametricJoinChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J

abstract
  transport-involution : {ℓP ℓA : Level} {Params : Type ℓP} {p : Params}
    (A : Params → Type ℓA) (r : p ≡ p) → r ∙ r ≡ refl
    → (x : A p) → subst A r (subst A r x) ≡ x
  transport-involution A r twice x = sym (substComposite A r r x)
    ∙ cong (λ q → subst A q x) twice ∙ transportRefl x

module _ {ℓA ℓB : Level} {A A' : Type ℓA} {B B' : Type ℓB}
  (p : A ≡ A') (q : B ≡ B') where

  join-along : (x : J.join A B)
    → PathP (λ i → J.join (p i) (q i)) x (J.join→ (transport p) (transport q) x)
  join-along (J.inl a) i = J.inl (transport-filler p a i)
  join-along (J.inr b) i = J.inr (transport-filler q b i)
  join-along (J.push a b j) i = J.push (transport-filler p a i) (transport-filler q b i) j

  join-transport : (x : J.join A B)
    → transport (λ i → J.join (p i) (q i)) x ≡ J.join→ (transport p) (transport q) x
  join-transport x = fromPathP (join-along x)

join-homotopy : {ℓA ℓB ℓC ℓD : Level} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} {D : Type ℓD}
  {f f' : A → C} {g g' : B → D} → ((a : A) → f a ≡ f' a) → ((b : B) → g b ≡ g' b)
  → (x : J.join A B) → J.join→ f g x ≡ J.join→ f' g' x
join-homotopy p q (J.inl a) i = J.inl (p a i)
join-homotopy p q (J.inr b) i = J.inr (q b i)
join-homotopy p q (J.push a b j) i = J.push (p a i) (q b i) j

module Natural {ℓP ℓV ℓA ℓB : Level} {Params : Type ℓP}
  (V : Params → Type ℓV) (A : Params → Type ℓA) (B : Params → Type ℓB)
  (chart : (p : Params) → V p ≃ J.join (A p) (B p)) where

  abstract
    natural : {p q : Params} (r : p ≡ q) (x : V p)
      → fst (chart q) (subst V r x)
        ≡ J.join→ (subst A r) (subst B r) (fst (chart p) x)
    natural r x = sym (substCommSlice V (λ p → J.join (A p) (B p)) (λ p → fst (chart p)) r x)
      ∙ join-transport (cong A r) (cong B r) (fst (chart _) x)

    natural-computes : {p q : Params} (r : p ≡ q) (x : V p)
      → natural r x ≡
        sym (substCommSlice V (λ p → J.join (A p) (B p)) (λ p → fst (chart p)) r x)
          ∙ join-transport (cong A r) (cong B r) (fst (chart _) x)
    natural-computes r x = refl
