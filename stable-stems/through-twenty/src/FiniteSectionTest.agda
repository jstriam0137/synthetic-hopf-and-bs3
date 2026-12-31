{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteSectionTest where

-- Compare the two ends of consecutive evaluation fibrations.
-- Connected loops at the left give an injection on components.
-- Connected loops at the right do the same for the second fibre.
-- If the two outer fibres agree and are finitely covered, the
-- second evaluation is constant on components.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import ColumnShift using (Connected; by-equiv)
open import FiniteSurjections using (Covered; Injective; cancel)

private
  module LiftMap {X Y : Type₀} (f : X → Y) where
    abstract
      promote : ((x y : X) → f x ≡ f y → S.∣ x ∣₂ ≡ S.∣ y ∣₂) → Injective (S.map f)
      promote h = S.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
        (λ x y p → T.rec (S.squash₂ _ _) (h x y) (Iso.fun S.PathIdTrunc₀Iso p))

  module At {X Y : Type₀} (f : X → Y) where
    module Left (x : X) (c : Connected (x ≡ x)) where
      add : f x ≡ f x → fiber f (f x)
      add p = x , p
      abstract
        inj : Injective (S.map add)
        inj = LiftMap.promote add λ p q t → T.rec (S.squash₂ _ _)
          (λ e → cong S.∣_∣₂ (subst (λ r → PathP (λ i → f (r i) ≡ f x) p q)
            e (λ i → snd (t i))))
          (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp c S.∣ cong fst t ∣₂ S.∣ refl ∣₂))

    module Right (x : X) (c : Connected (f x ≡ f x)) where
      F = fiber f (f x)
      abstract
        inj : Injective (S.map (fst {A = X} {B = λ y → f y ≡ f x}))
        inj = LiftMap.promote (λ (z : F) → fst z) λ { (a , p) (b , q) t →
          T.rec (S.squash₂ _ _) (λ r → cong S.∣_∣₂ (ΣPathP (t , toPathP r)))
            (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp
              (isOfHLevelRespectEquiv 0
                (S.map (q ∙_) , by-equiv _ (snd (compPathlEquiv q))) c)
              S.∣ transport (λ i → f (t i) ≡ f x) p ∣₂ S.∣ q ∣₂)) }

module Test {A B C D : Type₀} (f : A → B) (g : C → D) (a : A) (c : C)
  (middle : C ≃ (f a ≡ f a)) (outer : fiber f (f a) ≃ fiber g (g c)) where
  private
    F = fiber g (g c)
    module U = At.Left f a
    module V = At.Right g c

  abstract
    connected : Connected (a ≡ a) → Connected (g c ≡ g c) → Covered S.∥ F ∥₂ →
      isSurjection g → Connected D
    connected l r k onto = S.∣ g c ∣₂ , S.elim (λ _ → isProp→isSet (S.squash₂ _ _))
      (λ y → T.rec (S.squash₂ _ _) (λ { (v , t) → T.rec (S.squash₂ _ _)
        (λ { (z , p) → all z ∙ cong (S.map g) p ∙ cong S.∣_∣₂ t }) (sur S.∣ v ∣₂) }) (onto y))
      where
      incl : S.∥ F ∥₂ → S.∥ C ∥₂
      incl = S.map fst
      i : S.∥ C ∥₂ ≃ S.∥ f a ≡ f a ∥₂
      i = S.map (fst middle) , by-equiv _ (snd middle)
      j : S.∥ fiber f (f a) ∥₂ ≃ S.∥ F ∥₂
      j = S.map (fst outer) , by-equiv _ (snd outer)
      sur : isSurjection incl
      sur = cancel k incl (fst j ∘ S.map (U.add l) ∘ fst i)
        (V.inj r) (λ x y p → invEq (congEquiv i) (U.inj l _ _ (invEq (congEquiv j) p)))
      all : (z : S.∥ F ∥₂) → S.∣ g c ∣₂ ≡ S.map g (incl z)
      all = S.elim (λ _ → isProp→isSet (S.squash₂ _ _)) λ z → cong S.∣_∣₂ (sym (snd z))
