{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.CentralDoubleCover where

-- A two-element kernel is central, and changing a lift preserves its
-- square.  These are ordinary group proofs, with propositional choices
-- eliminated only into propositions or retained as mere choices.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

module Cover {ℓ ℓR : Level} {G : Group ℓ} {R : Group ℓR}
  (q : GroupHom G R) (z : G .fst)
  (zker : q .fst z ≡ GroupStr.1g (R .snd))
  (nontrivial : z ≡ GroupStr.1g (G .snd) → ⊥)
  (order2 : GroupStr._·_ (G .snd) z z ≡ GroupStr.1g (G .snd))
  (kernel : (k : G .fst) → q .fst k ≡ GroupStr.1g (R .snd)
    → PT.∥ (k ≡ GroupStr.1g (G .snd)) ⊎ (k ≡ z) ∥₁) where
  private
    module K = GroupStr (G .snd)
    module Q = GroupStr (R .snd)
    module H = IsGroupHom (q .snd)
    module Laws = GroupTheory G
    infixl 7 _*_
    _*_ = K._·_
    inv = K.inv
    unit = K.1g

  cancel-right : (u x : G .fst) → (u * inv x) * x ≡ u
  cancel-right u x = sym (K.·Assoc u (inv x) x)
    ∙ cong (u *_) (K.·InvL x) ∙ K.·IdR u

  central-commutes : (x : G .fst) → x * z ≡ z * x
  central-commutes x = PT.rec (K.is-set _ _) choose (kernel v vker)
    where
    v = (x * z) * inv x
    vker : q .fst v ≡ Q.1g
    vker = H.pres· (x * z) (inv x)
      ∙ cong₂ Q._·_ (H.pres· x z ∙ cong (Q._·_ (q .fst x)) zker ∙ Q.·IdR (q .fst x))
        (H.presinv x)
      ∙ Q.·InvR (q .fst x)
    vnot : v ≡ unit → ⊥
    vnot p = nontrivial (Laws.·CancelL x
      (sym (cancel-right (x * z) x) ∙ cong (_* x) p
        ∙ K.·IdL x ∙ sym (K.·IdR x)))
    choose : (v ≡ unit) ⊎ (v ≡ z) → x * z ≡ z * x
    choose (inl p) = Empty.rec (vnot p)
    choose (inr p) = sym (cancel-right (x * z) x) ∙ cong (_* x) p

  compare-lifts : (x y : G .fst) → q .fst x ≡ q .fst y
    → PT.∥ (x ≡ y) ⊎ (x ≡ z * y) ∥₁
  compare-lifts x y equal = PT.map choose (kernel (x * inv y) k)
    where
    k : q .fst (x * inv y) ≡ Q.1g
    k = H.pres· x (inv y) ∙ cong₂ Q._·_ equal (H.presinv y) ∙ Q.·InvR (q .fst y)
    choose : (x * inv y ≡ unit) ⊎ (x * inv y ≡ z)
      → (x ≡ y) ⊎ (x ≡ z * y)
    choose (inl p) = inl (sym (cancel-right x y) ∙ cong (_* y) p ∙ K.·IdL y)
    choose (inr p) = inr (sym (cancel-right x y) ∙ cong (_* y) p)

  twisted-square : (y : G .fst) → (z * y) * (z * y) ≡ y * y
  twisted-square y = K.·Assoc (z * y) z y ∙ cong (_* y)
    (sym (K.·Assoc z y z) ∙ cong (z *_) (central-commutes y)
      ∙ K.·Assoc z z y ∙ cong (_* y) order2 ∙ K.·IdL y)

  square-independent : (x y : G .fst) → q .fst x ≡ q .fst y → x * x ≡ y * y
  square-independent x y same = PT.rec (K.is-set _ _) choose (compare-lifts x y same)
    where
    choose : (x ≡ y) ⊎ (x ≡ z * y) → x * x ≡ y * y
    choose (inl p) = cong (λ x → x * x) p
    choose (inr p) = cong (λ x → x * x) p ∙ twisted-square y

  cube-lift : (x : G .fst)
    → Q._·_ (Q._·_ (q .fst x) (q .fst x)) (q .fst x) ≡ Q.1g
    → PT.∥ Σ[ c ∈ G .fst ] (q .fst c ≡ q .fst x) × ((c * c) * c ≡ unit) ∥₁
  cube-lift x third = PT.rec PT.squash₁ choose (kernel ((x * x) * x) k)
    where
    k : q .fst ((x * x) * x) ≡ Q.1g
    k = H.pres· (x * x) x ∙ cong (λ a → Q._·_ a (q .fst x)) (H.pres· x x) ∙ third
    choose : (((x * x) * x) ≡ unit) ⊎ (((x * x) * x) ≡ z)
      → PT.∥ Σ[ c ∈ G .fst ] (q .fst c ≡ q .fst x) × ((c * c) * c ≡ unit) ∥₁
    choose (inl e) = PT.∣ x , refl , e ∣₁
    choose (inr e) = PT.∣ z * x ,
      (H.pres· z x ∙ cong (λ a → Q._·_ a (q .fst x)) zker ∙ Q.·IdL (q .fst x)) ,
      (cong (_* (z * x)) (twisted-square x) ∙ K.·Assoc (x * x) z x
        ∙ cong (_* x) (central-commutes (x * x))
        ∙ sym (K.·Assoc z (x * x) x) ∙ cong (z *_) e ∙ order2) ∣₁
