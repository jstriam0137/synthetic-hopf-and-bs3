{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; pred-≤-pred; ≤-suc)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid; congSuspIso)
open import Cubical.HITs.Join using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Polar.JoinMaps as Maps
import SmallProjectiveDesuspension as Stage
open import TorusSmallRestriction using (BT)
open import TensorCoordinates public using (module CP; dimension)

T = typ BT
o = pt BT
b : (n : ℕ) → CP.HP n
b n = pt (CP.HP∙ n)

Sec : (T → Type₀) → ℕ → Type₀
Sec U n = (z : CP.HP n) → U (fst z)

Hit : (U : T → Type₀) (n : ℕ) → U o → Type₀
Hit U n u = PT.∥ Σ[ s ∈ Sec U n ] s (b n) ≡ u ∥₁

Constant : {A B : Type₀} → (A → B) → Type₀
Constant {A} {B} f = Σ[ y ∈ B ] ((x : A) → f x ≡ y)

Null : {A B : Type₀} → (A → B) → Type₀
Null f = PT.∥ Constant f ∥₁

sphere : (n : ℕ) → CP.coordinates n o ≃ S₊ (dimension n)
sphere zero = Stage.circle
sphere (suc n) = compEquiv (Maps.map-equiv (sphere n) Stage.circle)
  (fst (joinSphereEquiv∙ (dimension n) 1))

abstract
  change : {A B C : Type₀} (e : A ≃ B) (f : A → C) →
    Null (f ∘ invEq e) → Null f
  change e f = PT.map (λ { (v , p) → v , λ x → cong f (sym (retEq e x)) ∙ p (fst e x) })

private
  sphere-next : (n : ℕ) → Susp (CP.coordinates n o) ≃ S₊ (suc (dimension n))
  sphere-next zero = isoToEquiv (congSuspIso (equivToIso (sphere zero)))
  sphere-next (suc n) = isoToEquiv (congSuspIso (equivToIso (sphere (suc n))))

  module Compare {A B : Type₀} (Q : B → B) (a b : B) (paths : A → a ≡ b) where
    -- Fill the two hemispheres with the right-hand values. The difference
    -- between the sections is encoded in the family of meridian paths.
    test : Susp A → B
    test north = a
    test south = b
    test (merid u i) = paths u i

    abstract
      read : Constant (Q ∘ test) → Constant (λ u → cong Q (paths u))
      read (d , h) = (h north ∙∙ refl ∙∙ sym (h south)) , λ u →
        cong fst (compPath-unique (h north) refl (sym (h south))
          (cong Q (paths u) , λ j i → h (merid u i) (~ j))
          (_ , doubleCompPath-filler (h north) refl (sym (h south))))

module CompareSections (V : T → Type₀) (Q : (x : T) → V x → V x) where
  Even : Type₀
  Even = (n : ℕ) → n ≤ 2 → (f : S₊ (suc (dimension n)) → V o) → Null (Q o ∘ f)

  iter : (n : ℕ) (x : T) → V x → V x
  iter zero x a = a
  iter (suc n) x a = Q x (iter n x a)

  private
    module Step (n : ℕ) (bound : n ≤ 2) (s t : Sec V (suc n))
      (prev : (z : CP.HP n) → s (CP.inclusion n z) ≡ t (CP.inclusion n z)) where

      edge : (x : T) (p : o ≡ x) → CP.coordinates n x → s (x , inr p) ≡ t (x , inr p)
      edge x p u = sym (cong (λ w → s (x , w)) (push u p)) ∙∙ prev (x , u)
        ∙∙ cong (λ w → t (x , w)) (push u p)

      Right : (x : T) → o ≡ x → Type₀
      Right x p = Constant (λ u → cong (Q x) (edge x p u))

      module C = Compare (Q o) (s (o , inr refl)) (t (o , inr refl)) (edge o refl)
      e = sphere-next n

      abstract
        seed : Even → PT.∥ Right o refl ∥₁
        seed even = PT.map C.read (change e (Q o ∘ C.test) (even n bound (C.test ∘ invEq e)))

        -- Path induction extends the chosen right path and every
        -- comparison of meridians together, in the dependent family.
        glue : Right o refl → (z : CP.HP (suc n)) → Q (fst z) (s z) ≡ Q (fst z) (t z)
        glue r (x , inl u) = cong (Q x) (prev (x , u))
        glue r (x , inr p) = fst (J Right r p)
        glue r (x , push u p i) = adjust i
          where
          l : s (x , inl u) ≡ s (x , inr p)
          l = cong (λ w → s (x , w)) (push u p)
          h : t (x , inl u) ≡ t (x , inr p)
          h = cong (λ w → t (x , w)) (push u p)
          adjust : Square (cong (Q x) (prev (x , u))) (fst (J Right r p)) (cong (Q x) l) (cong (Q x) h)
          adjust = subst (λ q → Square (cong (Q x) (prev (x , u))) q (cong (Q x) l) (cong (Q x) h))
            (snd (J Right r p) u) (λ a j → Q x (doubleCompPath-filler (sym l) (prev (x , u)) h a j))

  abstract
    agree : Even → (n : ℕ) → n ≤ 3 → (s t : Sec V n) → s (b n) ≡ t (b n) →
      PT.∥ ((z : CP.HP n) → iter n (fst z) (s z) ≡ iter n (fst z) (t z)) ∥₁
    agree even zero d s t p = PT.∣ (λ z → subst (λ w → s w ≡ t w)
      (isContr→isProp CP.HP0-contractible (b 0) z) p) ∣₁
    agree even (suc n) d s t p = PT.rec PT.squash₁
      (λ h → PT.map (Step.glue n d' s' t' h) (Step.seed n d' s' t' h even))
      (agree even n (≤-suc d') (s ∘ CP.inclusion n) (t ∘ CP.inclusion n) p)
      where
      d' : n ≤ 2
      d' = pred-≤-pred d
      s' t' : Sec V (suc n)
      s' z = iter n (fst z) (s z)
      t' z = iter n (fst z) (t z)
