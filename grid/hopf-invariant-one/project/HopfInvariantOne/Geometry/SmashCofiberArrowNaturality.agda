{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberArrowNaturality where

-- Naturality of the canonical smash/cofiber comparison in a specified
-- square of its first-factor arrows. The square on the smash is the
-- actual bifunctor composition square, including the full pointed path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Pushout.Base using (cofib∙; inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.PointedCofiberArrowNaturality as Arrow
import HopfInvariantOne.Geometry.PointedYoneda as Yoneda
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashCofiber as Mapping
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Core

private variable ℓ : Level

curry-first-precompose : {A A' B Z : Pointed ℓ}
  (a : A →∙ A') (u : A' ⋀∙ B →∙ Z)
  → Iso.inv (Smash.adjunctionIso A B Z) (u ∘∙ (a ⋀→∙ idfun∙ B))
    ≡ Iso.inv (Smash.adjunctionIso A' B Z) u ∘∙ a
curry-first-precompose {A = A} {A' = A'} {B = B} {Z = Z} a u =
  cong (Iso.inv (Smash.adjunctionIso A B Z))
    (cong (_∘∙ (a ⋀→∙ idfun∙ B)) (sym (Iso.sec (Smash.adjunctionIso A' B Z) u))
     ∙ Smash.uncurry-precompose a (Iso.inv (Smash.adjunctionIso A' B Z) u))
  ∙ Iso.ret (Smash.adjunctionIso A B Z) (Iso.inv (Smash.adjunctionIso A' B Z) u ∘∙ a)

module Construction {A B A' B' : Pointed ℓ}
  (f : A →∙ B) (g : A' →∙ B') (a : A →∙ A') (b : B →∙ B')
  (square : b ∘∙ f ≡ g ∘∙ a) (K : Pointed ℓ) where

  module Plain = Arrow.Construction f g a b square

  smashed-square : (b ⋀→∙ idfun∙ K) ∘∙ (f ⋀→∙ idfun∙ K)
    ≡ (g ⋀→∙ idfun∙ K) ∘∙ (a ⋀→∙ idfun∙ K)
  smashed-square =
    sym (⋀→∙-comp f b (idfun∙ K) (idfun∙ K))
    ∙ cong (_⋀→∙ (idfun∙ K ∘∙ idfun∙ K)) square
    ∙ ⋀→∙-comp a g (idfun∙ K) (idfun∙ K)

  module Smashed = Arrow.Construction (f ⋀→∙ idfun∙ K) (g ⋀→∙ idfun∙ K)
    (a ⋀→∙ idfun∙ K) (b ⋀→∙ idfun∙ K) smashed-square

  smashed-square-core : (x : typ A) (k : typ K)
    → Smashed.square-at (inr (x , k))
      ≡ cong (λ y → inr (y , k)) (Plain.square-at x)
  smashed-square-core x k = cong-∙ ev p₁ (p₂ ∙ p₃)
    ∙ cong (refl ∙_) (cong-∙ ev p₂ p₃)
    ∙ sym (lUnit (cong (λ y → inr (y , k)) (Plain.square-at x) ∙ refl))
    ∙ sym (rUnit (cong (λ y → inr (y , k)) (Plain.square-at x)))
    where
    ev : (A ⋀∙ K →∙ B' ⋀∙ K) → typ (B' ⋀∙ K)
    ev q = q .fst (inr (x , k))
    p₁ = sym (⋀→∙-comp f b (idfun∙ K) (idfun∙ K))
    p₂ = cong (_⋀→∙ (idfun∙ K ∘∙ idfun∙ K)) square
    p₃ = ⋀→∙-comp a g (idfun∙ K) (idfun∙ K)

  module Into (Z : Pointed ℓ) where
    private
      transform-f = Iso.fun (Mapping.coneSmashIso f K Z)
      transform-g = Iso.fun (Mapping.coneSmashIso g K Z)

    codomain : (c : Cone.PointedCone g (K →∙ Z ∙))
      → transform-f (Plain.precompose (K →∙ Z ∙) c) .fst
        ≡ Smashed.precompose Z (transform-g c) .fst
    codomain c =
      cong Smash.uncurry (Plain.codomain (K →∙ Z ∙) c)
      ∙ sym (Smash.uncurry-precompose b (c .fst))
      ∙ sym (Smashed.codomain Z (transform-g c))

    codomain-core : (c : Cone.PointedCone g (K →∙ Z ∙)) (y : typ B) (k : typ K)
      → cong (λ q → q .fst (inr (y , k))) (codomain c) ≡ refl
    codomain-core c y k = cong-∙ ev p₁ (p₂ ∙ p₃)
      ∙ loops-zero
        (cong (cong (λ q → q .fst k)) (Plain.codomain-at (K →∙ Z ∙) c y))
        (cong-∙ ev p₂ p₃ ∙ loops-zero
          (cong sym (Core.uncurry-precompose-core b (c .fst) y k))
          (cong sym (Smashed.codomain-at Z (transform-g c) (inr (y , k)))))
      where
      ev : (B ⋀∙ K →∙ Z) → typ Z
      ev q = q .fst (inr (y , k))
      p₁ = cong Smash.uncurry (Plain.codomain (K →∙ Z ∙) c)
      p₂ = sym (Smash.uncurry-precompose b (c .fst))
      p₃ = sym (Smashed.codomain Z (transform-g c))
      loops-zero : {z : typ Z} {p q : z ≡ z} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
      loops-zero p-zero q-zero = cong₂ _∙_ p-zero q-zero ∙ sym (rUnit refl)

    private
      null-core-left : (c : Cone.PointedCone g (K →∙ Z ∙)) (x : typ A) (k : typ K)
        → cong (λ q → q .fst (inr (x , k)))
            (transform-f (Plain.precompose (K →∙ Z ∙) c) .snd)
          ≡ cong (λ y → c .fst .fst y .fst k) (Plain.square-at x)
            ∙ cong (λ q → q .fst (a .fst x) .fst k) (c .snd)
      null-core-left c x k =
        Core.cone-smash-null-core f K (Plain.precompose (K →∙ Z ∙) c) x k
        ∙ cong (cong (λ q → q .fst k)) (Plain.null-at (K →∙ Z ∙) c x)
        ∙ cong-∙ (λ q → q .fst k)
            (cong (c .fst .fst) (Plain.square-at x))
            (cong (λ q → q .fst (a .fst x)) (c .snd))

      null-core-right : (c : Cone.PointedCone g (K →∙ Z ∙)) (x : typ A) (k : typ K)
        → cong (λ q → q .fst (inr (x , k)))
            (Smashed.precompose Z (transform-g c) .snd)
          ≡ cong (λ y → c .fst .fst y .fst k) (Plain.square-at x)
            ∙ cong (λ q → q .fst (a .fst x) .fst k) (c .snd)
      null-core-right c x k = Smashed.null-at Z (transform-g c) (inr (x , k))
        ∙ cong₂ _∙_
            (cong (cong (Smash.uncurry (c .fst) .fst)) (smashed-square-core x k))
            (Core.cone-smash-null-core g K c (a .fst x) k)

    cone-square : (c : Cone.PointedCone g (K →∙ Z ∙))
      → transform-f (Plain.precompose (K →∙ Z ∙) c)
        ≡ Smashed.precompose Z (transform-g c)
    cone-square c = Core.cone-smash-path-from-core f left right (codomain c)
      (λ x k → null-core-left c x k ∙ sym (null-core-right c x k)
        ∙ lUnit (cong (λ q → q .fst (inr (x , k))) (right .snd))
        ∙ cong (_∙ cong (λ q → q .fst (inr (x , k))) (right .snd))
            (sym (codomain-core c (f .fst x) k)))
      where
      left = transform-f (Plain.precompose (K →∙ Z ∙) c)
      right = Smashed.precompose Z (transform-g c)

    mapping-square : (u : cofib∙ (g .fst) ⋀∙ K →∙ Z)
      → Iso.fun (Mapping.cofiberSmashMappingIso f K Z)
          (u ∘∙ (Plain.map ⋀→∙ idfun∙ K))
        ≡ Iso.fun (Mapping.cofiberSmashMappingIso g K Z) u ∘∙ Smashed.map
    mapping-square u =
      cong (λ q → extension (transform-f (extract q))) (curry-first-precompose Plain.map u)
      ∙ cong (λ c → extension (transform-f c))
          (Plain.extraction-precompose (K →∙ Z ∙) curried)
      ∙ cong extension (cone-square cone)
      ∙ sym (Smashed.extension-precompose Z (transform-g cone))
      where
      curried = Iso.inv (Smash.adjunctionIso (cofib∙ (g .fst)) K Z) u
      cone = Iso.inv (Cone.pointedConeMappingIso g (K →∙ Z ∙)) curried
      extract = Iso.inv (Cone.pointedConeMappingIso f (K →∙ Z ∙))
      extension = Iso.fun (Cone.pointedConeMappingIso (f ⋀→∙ idfun∙ K) Z)

  forward-square : (Plain.map ⋀→∙ idfun∙ K) ∘∙ Mapping.Comparison.forward f K
    ≡ Mapping.Comparison.forward g K ∘∙ Smashed.map
  forward-square = Y.compare (Mapping.cofiberSmashMappingIso g K)
    Smashed.map (Plain.map ⋀→∙ idfun∙ K) Into.mapping-square
    where
    module Y = Yoneda.Construction
      (Mapping.Comparison.Source f K) (Mapping.Comparison.Target f K)
      (Mapping.cofiberSmashMappingIso f K) (Core.cofiber-smash-postcompose f K)
