{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ThreeRaySegments where

-- Literal three-ray segments in the common iterated join.  Both charts
-- will be compared to maps assembled from these same segments.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*; isPropUnit*)
import Cubical.HITs.Join as Jn

private
  variable
    ℓ ℓ' : Level
    N A D : Type ℓ
    N' A' D' : Type ℓ'

Labels : (N A D : Type ℓ) → Type ℓ
Labels N A D = N ⊎ (A ⊎ D)
Space : (N A D : Type ℓ) → Type ℓ
Space N A D = Jn.join N (Jn.join A D)
ray : Labels N A D → Space N A D
ray (inl n) = Jn.inl n
ray (inr (inl a)) = Jn.inr (Jn.inl a)
ray (inr (inr d)) = Jn.inr (Jn.inr d)
Adjacent : Labels N A D → Labels N A D → Type _
Adjacent (inl n) (inl m) = n ≡ m
Adjacent (inl n) (inr _) = Unit*
Adjacent (inr _) (inl n) = Unit*
Adjacent (inr (inl a)) (inr (inl b)) = a ≡ b
Adjacent (inr (inl a)) (inr (inr d)) = Unit*
Adjacent (inr (inr d)) (inr (inl a)) = Unit*
Adjacent (inr (inr d)) (inr (inr e)) = d ≡ e

adjacent-prop : isSet N → isSet A → isSet D → (x y : Labels N A D) → isProp (Adjacent x y)
adjacent-prop sn sa sd (inl n) (inl m) = sn n m
adjacent-prop sn sa sd (inr (inl a)) (inr (inl b)) = sa a b
adjacent-prop sn sa sd (inr (inr d)) (inr (inr e)) = sd d e
adjacent-prop sn sa sd (inl n) (inr _) = isPropUnit*
adjacent-prop sn sa sd (inr _) (inl n) = isPropUnit*
adjacent-prop sn sa sd (inr (inl a)) (inr (inr d)) = isPropUnit*
adjacent-prop sn sa sd (inr (inr d)) (inr (inl a)) = isPropUnit*

segment : (x y : Labels N A D) → Adjacent x y → ray x ≡ ray y
segment (inl n) (inl m) p = cong Jn.inl p
segment (inl n) (inr (inl a)) _ = Jn.push n (Jn.inl a)
segment (inl n) (inr (inr d)) _ = Jn.push n (Jn.inr d)
segment (inr (inl a)) (inl n) _ = sym (Jn.push n (Jn.inl a))
segment (inr (inl a)) (inr (inl b)) p = cong (Jn.inr ∘ Jn.inl) p
segment (inr (inl a)) (inr (inr d)) _ = cong Jn.inr (Jn.push a d)
segment (inr (inr d)) (inl n) _ = sym (Jn.push n (Jn.inr d))
segment (inr (inr d)) (inr (inl a)) _ = sym (cong Jn.inr (Jn.push a d))
segment (inr (inr d)) (inr (inr e)) p = cong (Jn.inr ∘ Jn.inr) p

on-labels : (N → N') → (A → A') → (D → D') → Labels N A D → Labels N' A' D'
on-labels f g h (inl n) = inl (f n)
on-labels f g h (inr (inl a)) = inr (inl (g a))
on-labels f g h (inr (inr d)) = inr (inr (h d))
projection : (N → N') → (A → A') → (D → D') → Space N A D → Space N' A' D'
projection f g h = Jn.join→ f (Jn.join→ g h)
vertex : (f : N → N') (g : A → A') (h : D → D') (x : Labels N A D)
  → projection f g h (ray x) ≡ ray (on-labels f g h x)
vertex f g h (inl n) = refl
vertex f g h (inr (inl a)) = refl
vertex f g h (inr (inr d)) = refl

segment-image : (f : N → N') (g : A → A') (h : D → D')
  → isSet N' → isSet A' → isSet D' → (x y : Labels N A D)
  → (a : Adjacent x y) (b : Adjacent (on-labels f g h x) (on-labels f g h y))
  → PathP (λ i → vertex f g h x i ≡ vertex f g h y i)
      (cong (projection f g h) (segment x y a)) (segment (on-labels f g h x) (on-labels f g h y) b)
segment-image f g h sn sa sd (inl n) (inl m) a b i j = Jn.inl (sn (f n) (f m) (cong f a) b i j)
segment-image f g h sn sa sd (inl n) (inr (inl a)) u v = refl
segment-image f g h sn sa sd (inl n) (inr (inr d)) u v = refl
segment-image f g h sn sa sd (inr (inl a)) (inl n) u v = refl
segment-image f g h sn sa sd (inr (inl a)) (inr (inl b)) u v i j = Jn.inr (Jn.inl (sa (g a) (g b) (cong g u) v i j))
segment-image f g h sn sa sd (inr (inl a)) (inr (inr d)) u v = refl
segment-image f g h sn sa sd (inr (inr d)) (inl n) u v = refl
segment-image f g h sn sa sd (inr (inr d)) (inr (inl a)) u v = refl
segment-image f g h sn sa sd (inr (inr d)) (inr (inr e)) u v i j = Jn.inr (Jn.inr (sd (h d) (h e) (cong h u) v i j))

Bound : N → A → D → Labels N A D → Type _
Bound n a d (inl m) = m ≡ n
Bound n a d (inr (inl b)) = b ≡ a
Bound n a d (inr (inr e)) = e ≡ d
same-face : (n : N) (a : A) (d : D) (x y : Labels N A D)
  → Bound n a d x → Bound n a d y → Adjacent x y
same-face n a d (inl x) (inl y) p q = p ∙ sym q
same-face n a d (inl x) (inr _) p q = tt*
same-face n a d (inr _) (inl y) p q = tt*
same-face n a d (inr (inl x)) (inr (inl y)) p q = p ∙ sym q
same-face n a d (inr (inl x)) (inr (inr y)) p q = tt*
same-face n a d (inr (inr x)) (inr (inl y)) p q = tt*
same-face n a d (inr (inr x)) (inr (inr y)) p q = p ∙ sym q

shape : Labels N A D → Labels Unit Unit Unit
shape = on-labels (λ _ → tt) (λ _ → tt) (λ _ → tt)
mark : (n : N) (a : A) (d : D) (x : Labels N A D) → Bound n a d x
  → on-labels (λ _ → n) (λ _ → a) (λ _ → d) (shape x) ≡ x
mark n a d (inl m) p = cong inl (sym p)
mark n a d (inr (inl b)) p = cong (inr ∘ inl) (sym p)
mark n a d (inr (inr e)) p = cong (inr ∘ inr) (sym p)
