{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.SmashCornerNulls where

-- The two actual pointed nulls of the same corner composite. The first
-- follows the second input fiber null on the left smash arm; the other
-- traverses the full corner glue and follows the first input fiber null
-- on the right arm. They are not chosen from contractibility.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀_; _⋀∙→refl_)
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import Cubical.Foundations.Isomorphism
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Serre.SmashRelativeJoin as Cross
import HopfInvariantOne.Serre.StrictPointedMaps as Strict
import HopfInvariantOne.Serre.SmashAxisNull as Axis

private variable ℓ : Level

strict-compose : {A B : Pointed ℓ} {C D E F : Type ℓ}
  (f : typ A → C) (g : typ B → D) (h : C → E) (k : D → F)
  → (_⋀∙→refl_ {A = C , f (pt A)} {B = D , g (pt B)} h k)
       ∘∙ (_⋀∙→refl_ {A = A} {B = B} f g)
    ≡ (_⋀∙→refl_ {A = A} {B = B} (λ a → h (f a)) (λ b → k (g b)))
strict-compose {A = A} {B = B} f g h k =
  ΣPathP (funExt (Strict.smash-compose {A = A} {B = B} f g h k) , sym (rUnit refl))

module Construction (X Y : Pointed ℓ) {A B : Type ℓ} (f : typ X → A) (g : typ Y → B) where
  module J = Cross.Construction X Y f g
  F = J.FiberF
  G = J.FiberG
  T = F ⋀∙ G
  Kar = X ⋀∙ Y
  P = J.Latching

  u : T →∙ Kar
  u = _⋀∙→refl_ {A = F} {B = G} fst fst

  k : Kar →∙ P
  k = J.U.left ∘∙ J.S.vertical-before

  left-reduction : J.S.vertical-before ∘∙ u
    ≡ _⋀∙→refl_ {A = F} {B = G} fst (λ v → g (v .fst))
  left-reduction = strict-compose {A = F} {B = G} fst fst (λ t → t) g

  right-reduction : J.S.horizontal-before ∘∙ u
    ≡ _⋀∙→refl_ {A = F} {B = G} (λ v → f (v .fst)) fst
  right-reduction = strict-compose {A = F} {B = G} fst fst f (λ t → t)

  module LA = Axis.Right {A = F} {B = G} fst J.B∙
  module RA = Axis.Left J.A∙ {A = F} {B = G} fst

  left-arm : J.S.vertical-before ∘∙ u ≡ const∙ T (X ⋀∙ J.B∙)
  left-arm = left-reduction
    ∙ (λ i → _⋀∙→refl_ {A = F} {B = G} fst (λ v → v .snd i))
    ∙ LA.null

  right-arm : J.S.horizontal-before ∘∙ u ≡ const∙ T (J.A∙ ⋀∙ Y)
  right-arm = right-reduction
    ∙ (λ i → _⋀∙→refl_ {A = F} {B = G} (λ v → v .snd i) fst)
    ∙ RA.null

  left-null : k ∘∙ u ≡ const∙ T P
  left-null = ∘∙-assoc J.U.left J.S.vertical-before u
    ∙ cong (J.U.left ∘∙_) left-arm
    ∙ post∘∙ T J.U.left .snd

  right-null : k ∘∙ u ≡ const∙ T P
  right-null = cong (_∘∙ u) J.U.glue
    ∙ ∘∙-assoc J.U.right J.S.horizontal-before u
    ∙ cong (J.U.right ∘∙_) right-arm
    ∙ post∘∙ T J.U.right .snd

  comparison : T →∙ Ω P
  comparison = Iso.fun (ΩfunExtIso T P) (sym left-null ∙ right-null)
