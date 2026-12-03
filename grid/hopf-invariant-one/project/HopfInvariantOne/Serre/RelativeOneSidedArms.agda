{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.RelativeOneSidedArms where

-- The two arm terms really factor through the projection of only
-- one of the interval fibers. The other input retains its null path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_; ⋀→∙Homogeneous≡)
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Serre.SmashCornerNullValues as Values
import HopfInvariantOne.Serre.SmashCornerNulls as Arms
import HopfInvariantOne.Serre.SmashAxisNull as Axis

module Construction {ℓ : Level} (X Y : Pointed ℓ) {A B : Type ℓ}
  (f : typ X → A) (g : typ Y → B) where
  module V = Values.Construction X Y f g
  module N = V.N
  module J = N.J
  open Values using (apply-three)
  F = N.F
  G = N.G
  module L where
    domain = X ⋀∙ G
    project : N.T →∙ domain
    project = _⋀∙→refl_ {A = F} {B = G} fst (λ y → y)
    base : domain →∙ N.Kar
    base = _⋀∙→refl_ {A = X} {B = G} (λ x → x) fst
    reduction : J.S.vertical-before ∘∙ base
      ≡ _⋀∙→refl_ {A = X} {B = G} (λ x → x) (λ y → g (y .fst))
    reduction = Arms.strict-compose {A = X} {B = G} (λ x → x) fst (λ x → x) g
    module Z = Axis.Right {A = X} {B = G} (λ x → x) J.B∙
    move : J.S.vertical-before ∘∙ base ≡ const∙ domain (X ⋀∙ J.B∙)
    move = reduction ∙ (λ i → _⋀∙→refl_ {A = X} {B = G} (λ x → x) (λ y → y .snd i)) ∙ Z.null
    null : N.k ∘∙ base ≡ const∙ domain N.P
    null = ∘∙-assoc J.U.left J.S.vertical-before base ∙ cong (J.U.left ∘∙_) move
      ∙ post∘∙ domain J.U.left .snd
    product : domain →∙ fiber∙ N.k
    product = Lift.PointedLift.pointed-lift N.k base null
    module On (x : typ F) (y : typ G) where
      module P = V.On x y
      vertex : typ domain
      vertex = PO.inr (x .fst , y)
      traced : (λ i → move i .fst vertex) ≡ P.left-arm-path
      traced = apply-three (λ h → h .fst vertex) reduction
        (λ i → _⋀∙→refl_ {A = X} {B = G} (λ t → t) (λ w → w .snd i)) Z.null
        ∙ sym (lUnit P.left-arm-path)
      null-trace : (λ i → null i .fst vertex) ≡ P.left-path
      null-trace = apply-three (λ h → h .fst vertex) (∘∙-assoc J.U.left J.S.vertical-before base)
        (cong (J.U.left ∘∙_) move) (post∘∙ domain J.U.left .snd)
        ∙ cong (λ p → refl ∙ cong (J.U.left .fst) p ∙ J.U.left .snd) traced
        ∙ sym (lUnit P.left-path)

  module R where
    domain = F ⋀∙ Y
    project : N.T →∙ domain
    project = _⋀∙→refl_ {A = F} {B = G} (λ x → x) fst
    base : domain →∙ N.Kar
    base = _⋀∙→refl_ {A = F} {B = Y} fst (λ y → y)
    reduction : J.S.horizontal-before ∘∙ base
      ≡ _⋀∙→refl_ {A = F} {B = Y} (λ x → f (x .fst)) (λ y → y)
    reduction = Arms.strict-compose {A = F} {B = Y} fst (λ y → y) f (λ y → y)
    module Z = Axis.Left J.A∙ {A = F} {B = Y} (λ y → y)
    move : J.S.horizontal-before ∘∙ base ≡ const∙ domain (J.A∙ ⋀∙ Y)
    move = reduction ∙ (λ i → _⋀∙→refl_ {A = F} {B = Y} (λ x → x .snd i) (λ y → y)) ∙ Z.null
    null : N.k ∘∙ base ≡ const∙ domain N.P
    null = cong (_∘∙ base) J.U.glue ∙ ∘∙-assoc J.U.right J.S.horizontal-before base
      ∙ cong (J.U.right ∘∙_) move ∙ post∘∙ domain J.U.right .snd
    product : domain →∙ fiber∙ N.k
    product = Lift.PointedLift.pointed-lift N.k base null
    module On (x : typ F) (y : typ G) where
      module P = V.On x y
      vertex : typ domain
      vertex = PO.inr (x , y .fst)
      traced : (λ i → move i .fst vertex) ≡ P.right-arm-path
      traced = apply-three (λ h → h .fst vertex) reduction
        (λ i → _⋀∙→refl_ {A = F} {B = Y} (λ t → t .snd i) (λ w → w)) Z.null
        ∙ sym (lUnit P.right-arm-path)
      null-trace : (λ i → null i .fst vertex) ≡ P.right-path
      null-trace = cong-∙ (λ h → h .fst vertex) (cong (_∘∙ base) J.U.glue)
        (∘∙-assoc J.U.right J.S.horizontal-before base ∙ cong (J.U.right ∘∙_) move
          ∙ post∘∙ domain J.U.right .snd)
        ∙ cong (PO.push (PO.inr (x .fst , y .fst)) ∙_)
          (apply-three (λ h → h .fst vertex) (∘∙-assoc J.U.right J.S.horizontal-before base)
            (cong (J.U.right ∘∙_) move) (post∘∙ domain J.U.right .snd)
          ∙ cong (λ p → refl ∙ cong (J.U.right .fst) p ∙ J.U.right .snd) traced
          ∙ sym (lUnit (cong (J.U.right .fst) P.right-arm-path ∙ J.U.right .snd)))

  module Mapped (H : Pointed ℓ) (φ : fiber∙ N.k →∙ H) (hom : isHomogeneous H) where
    plain-left = Lift.PointedLift.pointed-lift N.k N.u N.left-null
    plain-right = Lift.PointedLift.pointed-lift N.k N.u N.right-null

    left-factor : φ ∘∙ plain-left ≡ (φ ∘∙ L.product) ∘∙ L.project
    left-factor = ⋀→∙Homogeneous≡ hom (λ x y → cong (φ .fst)
      (ΣPathP (refl , V.On.left-computation x y ∙ sym (L.On.null-trace x y))))
    right-factor : φ ∘∙ plain-right ≡ (φ ∘∙ R.product) ∘∙ R.project
    right-factor = ⋀→∙Homogeneous≡ hom (λ x y → cong (φ .fst)
      (ΣPathP (refl , V.On.right-computation x y ∙ sym (R.On.null-trace x y))))
