{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero; pred-≤-pred)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Join using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as PT
open import PowerAgreement public

module Along (U V : T → Type₀) (P : (x : T) → U x → U x)
  (Q : (x : T) → V x → V x) (M : (z : CP.HP 4) → U (fst z) → V (fst z)) where
  private module A = CompareSections V Q
  open A public using (Even)

  base : U o → V o
  base = M (b 4)
  eight : V o → V o
  eight v = Q o (Q o (Q o v))

  Odd : Type₀
  Odd = (n : ℕ) → n ≤ 3 → (f : S₊ (dimension n) → U o) →
    Null (eight ∘ base ∘ f) → Null (P o ∘ f)

  private
    abstract
      boost : (n : ℕ) → n ≤ 3 → (v w : V o) →
        A.iter n o v ≡ A.iter n o w → eight v ≡ eight w
      boost 0 d v w p = cong eight p
      boost 1 d v w p = cong (Q o ∘ Q o) p
      boost 2 d v w p = cong (Q o) p
      boost 3 d v w p = p
      boost (suc (suc (suc (suc n)))) d _ _ _ =
        Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred d))))

    -- Work one stage below an explicit inclusion into CP⁴. On the
    -- fibre at o the restriction of this inclusion is null, witnessed
    -- by join paths to its new right vertex.
    module Stage (n : ℕ) (d : n ≤ 3)
      (embed : (x : T) → CP.coordinates (suc n) x → CP.coordinates 4 x)
      (point : embed o (CP.coordinate-point (suc n)) ≡ CP.coordinate-point 4)
      (s : Sec U n) where

      inc : CP.HP n → CP.HP 4
      inc (x , u) = x , embed x (inl u)
      f : CP.coordinates n o → U o
      f u = s (o , u)
      left : Sec V n
      left z = M (inc z) (s z)

      vertex : CP.coordinates 4 o
      vertex = embed o (inr refl)
      radial : (u : CP.coordinates n o) → embed o (inl u) ≡ vertex
      radial u = cong (embed o) (push u refl)
      centre : vertex ≡ CP.coordinate-point 4
      centre = sym (radial (CP.coordinate-point n)) ∙ point

      abstract
        mapped : Even → (t : Sec V 4) → t (b 4) ≡ base (s (b n)) →
          Null (eight ∘ base ∘ f)
        mapped even t eq = PT.map (λ h → eight (t (o , vertex)) , λ u →
          cong (λ z → eight (M (o , z) (f u))) (sym (radial u ∙ centre))
          ∙ boost n d (left (o , u)) (t (inc (o , u))) (h (o , u))
          ∙ cong (λ z → eight (t (o , z))) (radial u))
          (A.agree even n d left (t ∘ inc) start)
          where
          start : left (b n) ≡ t (inc (b n))
          start = cong (λ z → M (o , z) (s (b n))) point ∙ sym eq
            ∙ cong (λ z → t (o , z)) (sym point)

        obstruction : ((u : U o) → Hit V 4 (base u)) → Even → Odd → Null (P o ∘ f)
        obstruction hit even odd = PT.rec PT.squash₁ (λ { (t , p) →
          PT.rec PT.squash₁ (λ { (w , q) → change (sphere n) (P o ∘ f)
            (odd n d (f ∘ invEq (sphere n)) PT.∣ w , q ∘ invEq (sphere n) ∣₁) })
            (mapped even t p) }) (hit (s (b n)))

      -- Transport the nullhomotopy in the entire family before
      -- recursing on the join. The left restriction is judgmental.
      Right : (x : T) → o ≡ x → Type₀
      Right x _ = Constant (λ u → P x (s (x , u)))

      glue : Constant (P o ∘ f) → Sec U (suc n)
      glue r (x , inl u) = P x (s (x , u))
      glue r (x , inr p) = fst (J Right r p)
      glue r (x , push u p i) = snd (J Right r p) u i

    module Build (hit : (u : U o) → Hit V 4 (base u)) (even : Even) (odd : Odd) where
      abstract
        step : (n : ℕ) (d : n ≤ 3)
          (embed : (x : T) → CP.coordinates (suc n) x → CP.coordinates 4 x)
          (point : embed o (CP.coordinate-point (suc n)) ≡ CP.coordinate-point 4)
          (u : U o) → Hit U n u → Hit U (suc n) (P o u)
        step n d embed point u = PT.rec PT.squash₁ (λ { (s , p) →
          PT.map (λ r → Stage.glue n d embed point s r , cong (P o) p)
            (Stage.obstruction n d embed point s hit even odd) })

        initial : (u : U o) → Hit U 0 u
        initial u = PT.∣ (λ z → subst U (snd z) u) , transportRefl u ∣₁

  abstract
    extend : ((u : U o) → Hit V 4 (base u)) → Even → Odd → (u : U o) →
      Hit U 4 (P o (P o (P o (P o u))))
    extend hit even odd u =
      step 3 (0 , refl) (λ _ x → x) refl (P o (P o (P o u)))
      (step 2 (1 , refl) (λ _ x → inl x) refl (P o (P o u))
      (step 1 (2 , refl) (λ _ x → inl (inl x)) refl (P o u)
      (step 0 (3 , refl) (λ _ x → inl (inl (inl x))) refl u (initial u))))
      where open Build hit even odd
