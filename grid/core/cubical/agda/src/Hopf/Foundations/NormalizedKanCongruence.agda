{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedKanCongruence where

-- Functoriality of paths for the pointwise Kan structure. The complete
-- normalized filler, including its unit cube, is retained throughout.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙-filler)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.NormalizedKan as Kan

private
  variable ℓX ℓS ℓT ℓA ℓB ℓE : Level

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module N = Kan.Structure unit constant

  congruenceFill : {A : Type ℓA} (f : A → N.Map)
    {a b c : A} (p : a ≡ b) (q : b ≡ c) → I → I → I → N.Map
  congruenceFill f {a = a} p q k j i = outS (N.fillMap
    {φ = j ∨ ~ j ∨ i ∨ ~ i}
    (λ l → λ { (j = i0) → f (compPath-filler p q l i)
               ; (j = i1) → N.concatenateFill (cong f p) (cong f q) l i
               ; (i = i0) → f a
               ; (i = i1) → f (q l) })
    (inS (f (p i))) k)

  congruence : {A : Type ℓA} (f : A → N.Map)
    {a b c : A} (p : a ≡ b) (q : b ≡ c) →
    cong f (p ∙ q) ≡ N.concatenate (cong f p) (cong f q)
  congruence f p q j i = congruenceFill f p q i1 j i

  compositionCube : {A : Type ℓA} {B : Type ℓB}
    (g : A → B) (f : B → N.Map)
    {a b c : A} (p : a ≡ b) (q : b ≡ c) →
    PathP (λ k → cong (λ x → f (g x)) (p ∙ q)
      ≡ congruence f (cong g p) (cong g q) k)
      (cong (cong f) (cong-∙ g p q))
      (congruence (λ x → f (g x)) p q)
  compositionCube g f {a = a} p q k j i = outS (N.compose
    {φ = k ∨ ~ k ∨ j ∨ ~ j ∨ i ∨ ~ i}
    (λ t → λ
      { (k = i0) → f (cong-∙∙-filler g refl p q t j i)
      ; (k = i1) → congruenceFill (λ x → f (g x)) p q t j i
      ; (j = i0) → f (g (compPath-filler p q t i))
      ; (j = i1) → congruenceFill f (cong g p) (cong g q) t k i
      ; (i = i0) → f (g a)
      ; (i = i1) → f (g (q t)) })
    (inS (f (g (p i)))))

  abstract
    compositionCoherence : {A : Type ℓA} {B : Type ℓB}
      (g : A → B) (f : B → N.Map)
      {a b c : A} (p : a ≡ b) (q : b ≡ c) →
      cong (cong f) (cong-∙ g p q)
        ∙ congruence f (cong g p) (cong g q)
      ≡ congruence (λ x → f (g x)) p q
    compositionCoherence g f p q = cong fst (compPath-unique
      refl (cong (cong f) (cong-∙ g p q))
      (congruence f (cong g p) (cong g q))
      ((cong (cong f) (cong-∙ g p q)
        ∙ congruence f (cong g p) (cong g q)) ,
       compPath-filler (cong (cong f) (cong-∙ g p q))
         (congruence f (cong g p) (cong g q)))
      (congruence (λ x → f (g x)) p q , compositionCube g f p q))

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {E : Type ℓE}
  (unit : X → S) (pre : S → T) (constant : X → E) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  module P = Kan.Precompose unit pre constant

  congruenceNatural : {A : Type ℓA} (f : A → Before.N.Map)
    {a b c : A} (p : a ≡ b) (q : b ≡ c) →
    cong (cong P.map) (Before.congruence f p q)
    ≡ After.congruence (λ x → P.map (f x)) p q
  congruenceNatural f p q = refl
