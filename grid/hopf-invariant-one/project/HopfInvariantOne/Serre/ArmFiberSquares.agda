{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.ArmFiberSquares where

-- The four arm inclusions in the adjacent latching comparison are
-- actual maps of the indicated arrows.  Normalizing their full fiber
-- values makes raw inclusions compatible with genuine square pasting.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Serre.AttachmentArmFactors as Outer
import HopfInvariantOne.Serre.CornerArmFactors as Inner
import HopfInvariantOne.Serre.SmashCornerNulls as Corner
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fib
open import HopfInvariantOne.Serre.RelativeFiberValues using (path-value; square-value)

module Construction {ℓ : Level} (X Y : Pointed ℓ) {A B : Type ℓ}
  (f : typ X → A) (g : typ Y → B) where
  module N = Corner.Construction X Y f g using (module J; k)
  module J = N.J
  module O = Outer.Construction X Y f g using (vertical-inclusion; horizontal-inclusion)
  module I = Inner.Construction X Y f g using (vertical-inclusion; horizontal-inclusion)
  module OV where
    v = J.S.vertical-after
    upper : J.A∙ ⋀∙ Y →∙ J.Latching
    upper = PO.inr , sym (PO.push (pt (X ⋀∙ Y)))
    lower = idfun∙ J.Ambient
    square : lower ∘∙ v ≡ J.attachment ∘∙ upper
    square = refl
    module S = Fib.Square v J.attachment upper lower square using (on-fiber)
    value : (z : typ (fiber∙ v)) → S.on-fiber .fst z ≡ O.vertical-inclusion .fst z
    value (z , p) = square-value v J.attachment upper lower square (z , p)
      ∙ ΣPathP (refl , sym (lUnit (p ∙ refl)) ∙ sym (rUnit p))
  module OH where
    h = J.S.horizontal-after
    upper : X ⋀∙ J.B∙ →∙ J.Latching
    upper = PO.inl , refl
    lower = idfun∙ J.Ambient
    square : lower ∘∙ h ≡ J.attachment ∘∙ upper
    square = refl
    module S = Fib.Square h J.attachment upper lower square using (on-fiber)
    value : (z : typ (fiber∙ h)) → S.on-fiber .fst z ≡ O.horizontal-inclusion .fst z
    value (z , p) = square-value h J.attachment upper lower square (z , p)
      ∙ ΣPathP (refl , sym (lUnit (p ∙ refl)) ∙ sym (rUnit p))
  module IV where
    v = J.S.vertical-before
    upper = idfun∙ (X ⋀∙ Y)
    lower = J.U.left
    square : lower ∘∙ v ≡ N.k ∘∙ upper
    square = sym (∘∙-idˡ N.k)
    module S = Fib.Square v N.k upper lower square using (on-fiber)
    value : (z : typ (fiber∙ v)) → S.on-fiber .fst z ≡ I.vertical-inclusion .fst z
    value (z , p) = square-value v N.k upper lower square (z , p)
      ∙ ΣPathP (refl , sym (lUnit _))
  module IH where
    h = J.S.horizontal-before
    upper = idfun∙ (X ⋀∙ Y)
    lower = J.U.right
    square : lower ∘∙ h ≡ N.k ∘∙ upper
    square = sym J.U.glue ∙ sym (∘∙-idˡ N.k)
    module S = Fib.Square h N.k upper lower square using (on-fiber)
    value : (z : typ (fiber∙ h)) → S.on-fiber .fst z ≡ I.horizontal-inclusion .fst z
    value (z , p) = square-value h N.k upper lower square (z , p)
      ∙ ΣPathP (refl , cong (λ t → sym t ∙ cong (lower .fst) p ∙ lower .snd)
        (cong-∙ (λ h → h .fst z) (sym J.U.glue) (sym (∘∙-idˡ N.k)) ∙ sym (rUnit _)))
      ∙ sym (path-value (lower ∘∙ h) N.k (sym J.U.glue) (Fib.post-fiber h lower .fst (z , p)))
