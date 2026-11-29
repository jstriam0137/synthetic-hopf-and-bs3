{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.KernelTwo where

-- A produced two-element kernel has exponent two and is exhausted by
-- its unit and any nonunit element.  Only ordinary finite set reasoning
-- is used; the kernel coordinate remains a mere choice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; _≟_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

private
  bool-exhaust : (a b : Bool) → ¬ (a ≡ b) → (x : Bool) → (x ≡ a) ⊎ (x ≡ b)
  bool-exhaust true true n x = Empty.rec (n refl)
  bool-exhaust false false n x = Empty.rec (n refl)
  bool-exhaust true false n true = inl refl
  bool-exhaust true false n false = inr refl
  bool-exhaust false true n false = inl refl
  bool-exhaust false true n true = inr refl

exhaust : {ℓ : Level} {X : Type ℓ} (e : X ≃ Bool)
  (a b : X) → ¬ (a ≡ b) → (x : X) → (x ≡ a) ⊎ (x ≡ b)
exhaust e a b n x = read (bool-exhaust (e .fst a) (e .fst b)
  (λ p → n (invEq (congEquiv {x = a} {y = b} e) p)) (e .fst x))
  where
  read : (e .fst x ≡ e .fst a) ⊎ (e .fst x ≡ e .fst b) → (x ≡ a) ⊎ (x ≡ b)
  read (inl p) = inl (invEq (congEquiv {x = x} {y = a} e) p)
  read (inr p) = inr (invEq (congEquiv {x = x} {y = b} e) p)

module Cover {ℓG ℓH : Level} {G : Group ℓG} {H : Group ℓH}
  (q : GroupHom G H)
  (two : PT.∥ fiber (q .fst) (GroupStr.1g (H .snd)) ≃ Bool ∥₁) where
  private
    module G = GroupStr (G .snd)
    module H = GroupStr (H .snd)
    module Q = IsGroupHom (q .snd)
    module Laws = GroupTheory G
    Kernel = fiber (q .fst) H.1g
    unit : Kernel
    unit = G.1g , Q.pres1
    path : {x y : Kernel} → x .fst ≡ y .fst → x ≡ y
    path = Σ≡Prop (λ _ → H.is-set _ _)

  only : (k z : G .fst) → q .fst k ≡ H.1g → q .fst z ≡ H.1g
    → ¬ (z ≡ G.1g) → PT.∥ (k ≡ G.1g) ⊎ (k ≡ z) ∥₁
  only k z kh zh ne = PT.map choose two
    where
    choose : Kernel ≃ Bool → (k ≡ G.1g) ⊎ (k ≡ z)
    choose e with exhaust e unit (z , zh) (λ p → ne (sym (cong fst p))) (k , kh)
    ... | inl p = inl (cong fst p)
    ... | inr p = inr (cong fst p)

  exponent : (k : G .fst) → q .fst k ≡ H.1g → G._·_ k k ≡ G.1g
  exponent k kh = PT.rec (G.is-set _ _) choose two
    where
    square-kernel : q .fst (G._·_ k k) ≡ H.1g
    square-kernel = Q.pres· k k ∙ cong₂ H._·_ kh kh ∙ H.·IdL H.1g
    choose : Kernel ≃ Bool → G._·_ k k ≡ G.1g
    choose e with e .fst (k , kh) ≟ e .fst unit
    ... | yes p = cong₂ G._·_ equal equal ∙ G.·IdL G.1g
      where equal = cong fst (invEq (congEquiv {x = k , kh} {y = unit} e) p)
    ... | no n = pick (exhaust e unit (k , kh)
        (λ p → n (sym (cong (e .fst) p))) (G._·_ k k , square-kernel))
      where
      nontrivial : ¬ (k ≡ G.1g)
      nontrivial p = n (cong (e .fst) (path p))
      pick : ((G._·_ k k , square-kernel) ≡ unit)
        ⊎ ((G._·_ k k , square-kernel) ≡ (k , kh)) → G._·_ k k ≡ G.1g
      pick (inl p) = cong fst p
      pick (inr p) = Empty.rec (nontrivial (Laws.idFromIdempotency k (sym (cong fst p))))
