{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberSwapNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inr; cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.SmashFactorNaturality as Factor
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Mapping
import HopfInvariantOne.Geometry.SmashCofiberSwapArrows as Arrow

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module O = Arrow.At f g using (v; v′; h; h′; module X; module Y; module V; module H; module Into)
  module Into (Z : Pointed ℓ) (c : Cone.PointedCone O.h′ Z) where
    module C = O.Into Z c using (module Core; yc; hc; left; right; codomain)
    module Core (a : typ A) (b : typ B) where
      u : typ (A ⋀∙ B)
      u = inr (a , b)
      ev : (A ⋀∙ B →∙ Z) → typ Z
      ev q = q .fst u
      target = cong (λ q → q .fst (inr (b , f .fst a))) (c .snd)

      left : cong ev (C.left .snd) ≡ target
      left = O.V.null-at Z C.yc u
        ∙ cong₂ _∙_ (cong (cong (C.yc .fst .fst)) (Factor.smash-square-core f g a b))
            (O.Y.null-at Z c (inr (f .fst a , b)) ∙ sym (lUnit target))
        ∙ sym (lUnit target)

      right : cong ev (C.right .snd) ≡ target
      right = O.X.null-at Z C.hc u
        ∙ sym (lUnit (cong (λ q → q .fst (inr (b , a))) (C.hc .snd)))
        ∙ O.H.null-at Z c (inr (b , a))
        ∙ cong (_∙ target) (cong (cong (c .fst .fst)) (cong sym (Factor.smash-square-core g f b a)))
        ∙ sym (lUnit target)

      face : cong ev (C.left .snd) ≡ cong (λ q → q .fst (inr (a , g .fst b))) C.codomain
          ∙ cong ev (C.right .snd)
      face = left ∙ sym right ∙ lUnit (cong ev (C.right .snd))
        ∙ cong (_∙ cong ev (C.right .snd)) (sym (C.Core.trivial a (g .fst b)))

    comparison : C.left ≡ C.right
    comparison = ΣPathP (C.codomain , Mapping.smash-null-square-from-core
      (cong (_∘∙ O.v) C.codomain) (C.left .snd) (C.right .snd) Core.face)

  private
    Z = cofib∙ (O.h′ .fst)
    u = idfun∙ Z
    source = Cone.pointedConeMappingIso O.v Z
    target = Cone.pointedConeMappingIso O.h′ Z
    c = Iso.inv target u
    ext = Iso.fun source
    module C = O.Into Z c
    e = Iso.fun target c

    via-left : (e ∘∙ O.Y.map) ∘∙ O.V.map ≡ ext C.left
    via-left = cong (_∘∙ O.V.map) (O.Y.extension-precompose Z c) ∙ O.V.extension-precompose Z C.yc

    via-right : (e ∘∙ O.H.map) ∘∙ O.X.map ≡ ext C.right
    via-right = cong (_∘∙ O.X.map) (O.H.extension-precompose Z c) ∙ O.X.extension-precompose Z C.hc

    cleanup : ∀ {U : Pointed ℓ} (j : U →∙ Z) → e ∘∙ j ≡ j
    cleanup j = cong (_∘∙ j) (Iso.sec target u) ∙ ∘∙-idʳ j

  square : O.Y.map ∘∙ O.V.map ≡ O.H.map ∘∙ O.X.map
  square = cong (_∘∙ O.V.map) (sym (cleanup O.Y.map)) ∙ via-left
    ∙ cong ext (Into.comparison Z c) ∙ sym via-right ∙ cong (_∘∙ O.X.map) (cleanup O.H.map)
