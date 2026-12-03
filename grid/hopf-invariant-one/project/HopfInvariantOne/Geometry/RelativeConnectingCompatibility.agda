{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeConnectingCompatibility where

-- Audit §0.1: the actual cofiber connecting map takes an actual relative
-- representative to the suspension unit of its actual fiber projection.
-- The statement holds before any truncation or stable-range restriction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; merid)
open import Cubical.HITs.Susp.Properties using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting; connecting∙)
import HopfInvariantOne.Geometry.FiberSquareNaturality as FS
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG

private
  variable
    ℓ : Level

module Compatibility {A B : Pointed ℓ} (f : A →∙ B) where
  module C = CG.Cogap f

  private
    connect = connecting (f .fst)

    quotient-base-computation : cong connect (C.quotient .snd)
      ≡ sym (merid (pt A))
    quotient-base-computation =
      cong-∙ connect (cong inr (sym (f .snd))) (sym (push (pt A)))
      ∙ sym (lUnit (sym (merid (pt A))))

  connecting-on-representative : (a : typ A) (p : f .fst a ≡ pt B)
    → Ω→ (connecting∙ (f .fst)) .fst (C.relative-loop .fst (a , p))
      ≡ toSuspPointed A .fst a
  connecting-on-representative a p =
    sym (rUnit (cong connect (C.relative-loop .fst (a , p))))
    ∙ cong-∙ connect (push a) (cong inr p ∙ C.quotient .snd)
    ∙ cong (merid a ∙_) (cong-∙ connect (cong inr p) (C.quotient .snd))
    ∙ cong (λ h → merid a ∙ (refl ∙ h)) quotient-base-computation
    ∙ cong (merid a ∙_) (sym (lUnit (sym (merid (pt A)))))

  connecting-square : Ω→ (connecting∙ (f .fst)) ∘∙ C.relative-loop
    ≡ toSuspPointed A ∘∙ FS.projection f
  connecting-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ { (a , p) → connecting-on-representative a p })

  connecting-homotopy-square : (n : ℕ)
    → compGroupHom (πAbMap n C.relative-loop) (πAbMap n (Ω→ (connecting∙ (f .fst))))
      ≡ compGroupHom (πAbMap n (FS.projection f)) (πAbMap n (toSuspPointed A))
  connecting-homotopy-square n = GroupHom≡ (funExt
    (πAbMap-square n C.relative-loop (toSuspPointed A)
      (FS.projection f) (Ω→ (connecting∙ (f .fst))) connecting-square))
