{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberFactorNaturality where

-- Naturality of the actual untruncated smash/cofiber mapping comparison
-- under a pointed map of the unaffected smash factor. The source map is
-- the actual specified-square cofiber map for the pinned smash square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Pushout.Base using (cofib∙; inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashFactorNaturality as Factor
import HopfInvariantOne.Geometry.SmashStaircase as Stair
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.PointedCofiberArrowNaturality as Arrow
import HopfInvariantOne.Geometry.SmashCofiber as Comparison
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Natural
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Canonical

private variable ℓ : Level

curry-factor : {A B B' Z : Pointed ℓ}
  (v : B →∙ B') (u : A ⋀∙ B' →∙ Z)
  → Iso.inv (Smash.adjunctionIso A B Z) (u ∘∙ (idfun∙ A ⋀→∙ v))
    ≡ Factor.precompose-map v Z ∘∙ Iso.inv (Smash.adjunctionIso A B' Z) u
curry-factor {A = A} {B = B} {B' = B'} {Z = Z} v u =
  cong (Iso.inv target)
    (cong (_∘∙ (idfun∙ A ⋀→∙ v)) (sym (Iso.sec source u))
      ∙ Factor.uncurry-factor v (Iso.inv source u))
  ∙ Iso.ret target (Factor.precompose-map v Z ∘∙ Iso.inv source u)
  where
  source = Smash.adjunctionIso A B' Z
  target = Smash.adjunctionIso A B Z

module Construction {A A' B B' : Pointed ℓ} (f : A →∙ A') (v : B →∙ B') where
  source-arrow : A ⋀∙ B →∙ A' ⋀∙ B
  source-arrow = f ⋀→∙ idfun∙ B

  target-arrow : A ⋀∙ B' →∙ A' ⋀∙ B'
  target-arrow = f ⋀→∙ idfun∙ B'

  on-domain : A ⋀∙ B →∙ A ⋀∙ B'
  on-domain = idfun∙ A ⋀→∙ v

  on-codomain : A' ⋀∙ B →∙ A' ⋀∙ B'
  on-codomain = idfun∙ A' ⋀→∙ v

  square : on-codomain ∘∙ source-arrow ≡ target-arrow ∘∙ on-domain
  square = sym (Stair.smash-square f v)

  module Cofiber = Arrow.Construction source-arrow target-arrow on-domain on-codomain square

  cofiber-map : cofib∙ (source-arrow .fst) →∙ cofib∙ (target-arrow .fst)
  cofiber-map = Cofiber.map

  smash-map : cofib∙ (f .fst) ⋀∙ B →∙ cofib∙ (f .fst) ⋀∙ B'
  smash-map = idfun∙ (cofib∙ (f .fst)) ⋀→∙ v

  module Into (Z : Pointed ℓ) where
    private
      pre = Factor.precompose-map v Z
      transform = Iso.fun (Comparison.coneSmashIso f B' Z)
      transform-smaller = Iso.fun (Comparison.coneSmashIso f B Z)
      left : Cone.PointedCone f (B' →∙ Z ∙) → Cone.PointedCone source-arrow Z
      left c = transform-smaller (Cone.pointed-cone-postcompose f pre c)
      right : Cone.PointedCone f (B' →∙ Z ∙) → Cone.PointedCone source-arrow Z
      right c = Cofiber.precompose Z (transform c)

      loops-zero : {T : Type ℓ} {t : T} {p q : t ≡ t}
        → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
      loops-zero p-zero q-zero = cong₂ _∙_ p-zero q-zero ∙ sym (rUnit refl)

    codomain : (c : Cone.PointedCone f (B' →∙ Z ∙))
      → left c .fst ≡ right c .fst
    codomain c = cong Smash.uncurry (Cone.postcompose-cone-codomain f pre c)
      ∙ sym (Factor.uncurry-factor v (c .fst))
      ∙ sym (Cofiber.codomain Z (transform c))

    codomain-core : (c : Cone.PointedCone f (B' →∙ Z ∙)) (a' : typ A') (b : typ B)
      → cong (λ q → q .fst (inr (a' , b))) (codomain c) ≡ refl
    codomain-core c a' b = cong-∙ ev p₁ (p₂ ∙ p₃)
      ∙ loops-zero
          (cong (cong (λ q → q .fst b)) (Natural.postcompose-cone-codomain-at f pre c a'))
          (cong-∙ ev p₂ p₃ ∙ loops-zero
            (cong sym (Factor.uncurry-factor-core v (c .fst) a' b))
            (cong sym (Cofiber.codomain-at Z (transform c) (inr (a' , b)))))
      where
      ev : (A' ⋀∙ B →∙ Z) → typ Z
      ev q = q .fst (inr (a' , b))
      p₁ = cong Smash.uncurry (Cone.postcompose-cone-codomain f pre c)
      p₂ = sym (Factor.uncurry-factor v (c .fst))
      p₃ = sym (Cofiber.codomain Z (transform c))

    left-null-core : (c : Cone.PointedCone f (B' →∙ Z ∙)) (a : typ A) (b : typ B)
      → cong (λ q → q .fst (inr (a , b))) (left c .snd)
        ≡ cong (λ q → q .fst a .fst (v .fst b)) (c .snd)
    left-null-core c a b =
      Natural.cone-smash-null-core f B (Cone.pointed-cone-postcompose f pre c) a b
      ∙ cong (cong (λ q → q .fst b)) (Natural.postcompose-cone-null-at f pre c a)
      ∙ cong-∙ (λ q → q .fst b)
          (cong (pre .fst) (cong (λ q → q .fst a) (c .snd))) (pre .snd)
      ∙ sym (rUnit (cong (λ q → q .fst a .fst (v .fst b)) (c .snd)))

    right-null-core : (c : Cone.PointedCone f (B' →∙ Z ∙)) (a : typ A) (b : typ B)
      → cong (λ q → q .fst (inr (a , b))) (right c .snd)
        ≡ cong (λ q → q .fst a .fst (v .fst b)) (c .snd)
    right-null-core c a b = Cofiber.null-at Z (transform c) (inr (a , b))
      ∙ cong₂ _∙_
          (cong (cong (transform c .fst .fst)) (cong sym (Factor.smash-square-core f v a b)))
          (Natural.cone-smash-null-core f B' c a (v .fst b))
      ∙ sym (lUnit (cong (λ q → q .fst a .fst (v .fst b)) (c .snd)))

    cone-square : (c : Cone.PointedCone f (B' →∙ Z ∙))
      → left c ≡ right c
    cone-square c = Natural.cone-smash-path-from-core f (left c) (right c) (codomain c)
      (λ a b → left-null-core c a b ∙ sym (right-null-core c a b)
        ∙ lUnit (cong (λ q → q .fst (inr (a , b))) (right c .snd))
        ∙ cong (_∙ cong (λ q → q .fst (inr (a , b))) (right c .snd))
            (sym (codomain-core c (f .fst a) b)))

    mapping-square : (u : cofib∙ (f .fst) ⋀∙ B' →∙ Z)
      → Iso.fun (Comparison.cofiberSmashMappingIso f B Z) (u ∘∙ smash-map)
        ≡ Iso.fun (Comparison.cofiberSmashMappingIso f B' Z) u ∘∙ cofiber-map
    mapping-square u =
      cong (λ t → extension (transform-smaller (extract t))) (curry-factor v u)
      ∙ cong (λ c → extension (transform-smaller c))
          (Natural.cone-extraction-postcompose f pre curried)
      ∙ cong extension (cone-square cone)
      ∙ sym (Cofiber.extension-precompose Z (transform cone))
      where
      curried = Iso.inv (Smash.adjunctionIso (cofib∙ (f .fst)) B' Z) u
      cone = Iso.inv (Cone.pointedConeMappingIso f (B' →∙ Z ∙)) curried
      extract = Iso.inv (Cone.pointedConeMappingIso f (B →∙ Z ∙))
      extension = Iso.fun (Cone.pointedConeMappingIso source-arrow Z)

  forward-square : smash-map ∘∙ Canonical.Left.forward f B
    ≡ Canonical.Left.forward f B' ∘∙ cofiber-map
  forward-square = sym (Canonical.Left.represents f B smash-map)
    ∙ cong (Iso.fun (Comparison.cofiberSmashMappingIso f B (cofib∙ (f .fst) ⋀∙ B')))
        (sym (∘∙-idʳ smash-map))
    ∙ Into.mapping-square (cofib∙ (f .fst) ⋀∙ B') (idfun∙ (cofib∙ (f .fst) ⋀∙ B'))
