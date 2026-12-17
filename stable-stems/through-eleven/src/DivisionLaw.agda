{-# OPTIONS --safe --cubical --guardedness #-}
module DivisionLaw where

-- A nullhomotopy after the Hopf projection of right division
-- forces the normalized meridians to preserve multiplication.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Equiv using (isEquiv; retEq)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit; lUnit)
open import Cubical.HITs.Join using (inl; inr; push)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import HopfAction using (module Division)

private
  cancel-left : ∀ {ℓ} {Y : Type ℓ} {x y z : Y} (p : x ≡ y) {r s : y ≡ z} →
    p ∙ r ≡ p ∙ s → r ≡ s
  cancel-left {y = y} {z = z} p {r} {s} e =
    lUnit r ∙ cong (_∙ r) (sym (lCancel p)) ∙ sym (assoc (sym p) p r)
    ∙ cong (sym p ∙_) e ∙ assoc (sym p) p s ∙ cong (_∙ s) (lCancel p) ∙ sym (lUnit s)

module On (X : Pointed₀) (m : typ X → typ X → typ X)
  (left : (a : typ X) → m (pt X) a ≡ a)
  (right : (a : typ X) → m a (pt X) ≡ a)
  (rows : (a : typ X) → isEquiv (m a))
  (cols : (x : typ X) → isEquiv (λ a → m a x)) where

  module H = Division X (λ x a → m a x) cols rows

  module _ {ℓ : Level} {Y : Type ℓ} (f : Susp (typ X) → Y) where
    mer : typ X → f north ≡ f south
    mer a = cong f (merid a)

    module _ (y : Y) (null : (z : H.JX) → y ≡ f (H.p z)) where
      private
        u = pt X
        α : typ X → y ≡ f north
        α x = null (inl x)
        β : typ X → y ≡ f south
        β a = null (inr a)

        edge : (x b : typ X) → α x ∙ mer (H.divide x b) ≡ β b
        edge x b = cong fst (compPath-unique refl (α x) (mer (H.divide x b))
          (_ , compPath-filler (α x) _) (_ , λ i → null (push x b i)))

        translate : (a x : typ X) → α x ∙ mer a ≡ β (m a x)
        translate a x = cong (λ z → α x ∙ mer z)
          (sym (retEq ((λ t → m t x) , cols x) a)) ∙ edge x (m a x)

        align : (x : typ X) → α u ∙ (mer x ∙ sym (mer u)) ≡ α x
        align x = assoc (α u) (mer x) (sym (mer u))
          ∙ cong (_∙ sym (mer u)) (translate x u ∙ cong β (right x ∙ sym (left x))
            ∙ sym (translate u x))
          ∙ sym (assoc (α x) (mer u) (sym (mer u)))
          ∙ cong (α x ∙_) (rCancel (mer u)) ∙ sym (rUnit (α x))

      abstract
        law : (a x : typ X) → (mer x ∙ sym (mer u)) ∙ mer a ≡ mer (m a x)
        law a x = cancel-left (α u) (assoc (α u) (mer x ∙ sym (mer u)) (mer a)
          ∙ cong (_∙ mer a) (align x) ∙ translate a x
          ∙ sym (translate (m a x) u ∙ cong β (right (m a x))))
