{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AttachmentArmFactors where

-- Both mixed maps extracted by inserting an input boundary factor
-- through the fiber of the corresponding smash arm.  The factor is
-- canonical and independent of the other arrow's deeper stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; ⋀→∙Homogeneous≡)
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Serre.RelativeJoinLeftBoundary as Left
import HopfInvariantOne.Serre.RelativeJoinRightBoundary as Right
import HopfInvariantOne.Serre.MixedFiberCores as Cores
open import HopfInvariantOne.Serre.RelativeFiberValues using (square-value)
import HopfInvariantOne.Serre.SmashRelativeJoin as Relative

private variable ℓ : Level

cancel-rebase : {Z : Type ℓ} {x w u z : Z} (q : x ≡ w) (p : w ≡ z) (a b : u ≡ z)
  → a ≡ b → refl ∙ (q ∙ p ∙ sym a) ∙ b ≡ q ∙ p
cancel-rebase q p a b eq = sym (lUnit _) ∙ cong ((q ∙ p ∙ sym a) ∙_) (sym eq)
  ∙ sym (assoc q (p ∙ sym a) a) ∙ cong (q ∙_)
    (sym (assoc p (sym a) a) ∙ cong (p ∙_) (lCancel a) ∙ sym (rUnit p))

module Construction (X Y : Pointed ℓ) {A B : Type ℓ} (f : typ X → A) (g : typ Y → B) where
  module J = Relative.Construction X Y f g
  module V = Cores.Vertical J.A∙ Y g using (v; core; trace)
  module H = Cores.Horizontal X J.B∙ f using (h; core; trace)
  module L = Left.Construction X Y f g using (mixed; axis)
  module R = Right.Construction X Y f g using (mixed; axis)
  Z = fiber∙ J.attachment

  vertical-inclusion : fiber∙ V.v →∙ Z
  vertical-inclusion .fst (a , p) = PO.inr a , p
  vertical-inclusion .snd = ΣPathP (sym (PO.push (pt (X ⋀∙ Y))) , refl)
  horizontal-inclusion : fiber∙ H.h →∙ Z
  horizontal-inclusion .fst (b , p) = PO.inl b , p
  horizontal-inclusion .snd = refl

  raw-left : (a : A) (y : typ J.FiberG) → L.mixed .fst (PO.inr (a , y))
    ≡ vertical-inclusion .fst (V.core .fst (PO.inr (a , y)))
  raw-left a y = square-value J.rebased-attachment J.attachment J.source-change J.target-change
      J.rebasing-square _
    ∙ ΣPathP (refl , cancel-rebase (cong (λ b → PO.inr (a , b)) (y .snd)) (L.axis a)
        (L.axis (pt J.A∙)) J.target-base refl ∙ sym (V.trace a y))

  base-axis : R.axis (pt J.B∙) ≡ J.target-base
  base-axis i j = PO.push (PO.push tt (~ i)) (~ j)
  raw-right : (x : typ J.FiberF) (b : B) → R.mixed .fst (PO.inr (x , b))
    ≡ horizontal-inclusion .fst (H.core .fst (PO.inr (x , b)))
  raw-right x b = square-value J.rebased-attachment J.attachment J.source-change J.target-change
      J.rebasing-square _
    ∙ ΣPathP (refl , cancel-rebase (cong (λ a → PO.inr (a , b)) (x .snd)) (R.axis b)
        (R.axis (pt J.B∙)) J.target-base base-axis ∙ sym (H.trace x b))

  module Mapped (D : Pointed ℓ) (hom : isHomogeneous D) (φ : Z →∙ D) where
    first-factor : φ ∘∙ L.mixed ≡ (φ ∘∙ vertical-inclusion) ∘∙ V.core
    first-factor = ⋀→∙Homogeneous≡ hom (λ a y → cong (φ .fst) (raw-left a y))
    second-factor : φ ∘∙ R.mixed ≡ (φ ∘∙ horizontal-inclusion) ∘∙ H.core
    second-factor = ⋀→∙Homogeneous≡ hom (λ x b → cong (φ .fst) (raw-right x b))
