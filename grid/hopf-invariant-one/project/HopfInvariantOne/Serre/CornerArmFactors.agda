{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.CornerArmFactors where

-- The two mixed maps output by the doubled-corner derivative factor
-- through the same single-smash-arrow fiber cores used when inserting
-- the boundary on the neighboring interval.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; ⋀→∙Homogeneous≡)
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Serre.MixedFiberCores as Core
import HopfInvariantOne.Serre.RelativeOneSidedArms as Old
open import HopfInvariantOne.Serre.SmashCornerNullValues using (apply-three)
open import HopfInvariantOne.Serre.RelativeFiberValues using (path-value)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber

module Construction {ℓ : Level} (X Y : Pointed ℓ) {A B : Type ℓ}
  (f : typ X → A) (g : typ Y → B) where
  module U = Old.Construction X Y f g using (module L; module R; module N; module J)
  module J = U.J
  module N = U.N
  module V = Core.Vertical X Y g using (v; move; core)
  module H = Core.Horizontal X Y f using (h; move; core)
  Z = fiber∙ N.k

  vertical-inclusion : fiber∙ V.v →∙ Z
  vertical-inclusion = Fiber.post-fiber V.v J.U.left
  horizontal-inclusion : fiber∙ H.h →∙ Z
  horizontal-inclusion = Fiber.ArrowPath.on-fiber (J.U.right ∘∙ H.h) N.k (sym J.U.glue)
    ∘∙ Fiber.post-fiber H.h J.U.right

  left-value : (z : X ⋀ J.FiberG)
    → U.L.product .fst z ≡ vertical-inclusion .fst (V.core .fst z)
  left-value z = ΣPathP (refl ,
    apply-three (λ h → h .fst z) (∘∙-assoc J.U.left J.S.vertical-before U.L.base)
      (cong (J.U.left ∘∙_) U.L.move) (post∘∙ U.L.domain J.U.left .snd) ∙ sym (lUnit _))

  right-value : (z : J.FiberF ⋀ Y)
    → U.R.product .fst z ≡ horizontal-inclusion .fst (H.core .fst z)
  right-value z = ΣPathP (refl ,
      cong-∙ (λ h → h .fst z) (cong (_∘∙ U.R.base) J.U.glue)
        (∘∙-assoc J.U.right J.S.horizontal-before U.R.base
        ∙ cong (J.U.right ∘∙_) U.R.move ∙ post∘∙ U.R.domain J.U.right .snd)
      ∙ cong ((λ i → J.U.glue i .fst (U.R.base .fst z)) ∙_)
        (apply-three (λ h → h .fst z) (∘∙-assoc J.U.right J.S.horizontal-before U.R.base)
          (cong (J.U.right ∘∙_) U.R.move) (post∘∙ U.R.domain J.U.right .snd) ∙ sym (lUnit _)))
    ∙ sym (path-value (J.U.right ∘∙ H.h) N.k (sym J.U.glue)
      (Fiber.post-fiber H.h J.U.right .fst (H.core .fst z)))

  module Mapped (D : Pointed ℓ) (hom : isHomogeneous D) (φ : Z →∙ D) where
    first-factor : φ ∘∙ U.L.product ≡ (φ ∘∙ vertical-inclusion) ∘∙ V.core
    first-factor = →∙Homogeneous≡ hom (funExt λ z → cong (φ .fst) (left-value z))
    second-factor : φ ∘∙ U.R.product ≡ (φ ∘∙ horizontal-inclusion) ∘∙ H.core
    second-factor = →∙Homogeneous≡ hom (funExt λ z → cong (φ .fst) (right-value z))
