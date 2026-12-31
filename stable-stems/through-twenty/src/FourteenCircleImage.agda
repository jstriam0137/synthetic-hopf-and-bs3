{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCircleImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period) renaming (send to push-period)
open IsGroupHom

-- Evaluating a circle-bundle representative after suspension factors
-- E¹³ through the fourteenfold suspension of the sixteen-skeleton.
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import SuspensionComposition using (iterate; module Along)
open import EightIncidence using (Model; stages)
open import FourteenCircleLayer using (S)
import CircleReach
import FourteenCircleAssembly
import SuspendedClasses
import LongCircleTest
open import FourteenThreeDescent using (doubles)

G = π'Gr 16 (S₊∙ 3)
E = iterate 16 2 13

private
  eval : Susp L → S₊ 3
  eval north = north
  eval south = north
  eval (merid u i) = u i

  abstract
    unbased : (v : S₊ 16 → L) → Sphere.value 15 v ≡ ST.∣ (eval ∘ suspFun v , refl) ∣₂
    unbased v = Tr.rec (ST.squash₂ _ _) (λ p →
      Read.pointed 15 (v , p) ∙ SuspendedClasses.pointed (isConnectedSubtr 3 1 (sphereConnected 3))
        (botᵣ {A = S₊∙ 2} 16 (v , p)) (eval ∘ suspFun v , refl)
        (funExt λ { north → refl ; south → refl ; (merid x i) → refl }))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))
        (v (ptSn 16)) refl))

module Via {X : Type₀} (h : X → L)
    (reach : (x : fst G) → T.∥ Σ[ v ∈ (S₊ 16 → X) ] Sphere.value 15 (h ∘ v) ≡ x ∥₁) where
  f : S X →∙ S₊∙ 16
  f = up 13 (eval ∘ suspFun h) , refl
  send = π'∘∙Hom 29 f

  abstract
    check : (v : S₊ 16 → X) →
      fst send ST.∣ (up 14 v , refl) ∣₂ ≡ fst E (Sphere.value 15 (h ∘ v))
    check v = sym (cong (fst E) (unbased (h ∘ v))
      ∙ Along.computes 16 2 13 (eval ∘ suspFun (h ∘ v) , refl)
      ∙ SuspendedClasses.pointed (isConnectedSubtr 3 14 (sphereConnected 16))
        (Along.ordinary 16 2 13 (eval ∘ suspFun (h ∘ v) , refl))
        (f ∘∙ (up 14 v , refl))
        (cong (λ w → up 13 (eval ∘ w)) (compose 1 h v)
          ∙ compose 13 (eval ∘ suspFun h) (suspFun v)))

    factors : (x : fst G) → isInIm send (fst E x)
    factors x = T.map (λ { (v , p) → ST.∣ (up 14 v , refl) ∣₂ , check v ∙ cong (fst E) p }) (reach x)

Stable = π'Gr 29 (S₊∙ 16)
ImageExponent : ℕ → Type₀
ImageExponent n = (v : fst G) → Period n Stable (fst E v)

module On (s : Model) where
  private module A = LongCircleTest.At s
  module R = Via A.project (CircleReach.From.reach 13 A.to-R A.covers)
  abstract
    image : ImageExponent 360
    image x = T.rec (ST.squash₂ _ _) (λ { (v , p) →
      cong (pos 360 ℤ[ Stable ]·_) (sym p)
      ∙ push-period {n = 360} R.send v (FourteenCircleAssembly.On.eight s v) }) (R.factors x)

abstract
  image : ImageExponent 360
  image x = T.rec (ST.squash₂ _ _) (λ s → On.image s x) stages

  reduce : (n : ℕ) → ImageExponent (n · 2) → ImageExponent n
  reduce n e v = T.rec (ST.squash₂ _ _) (λ { (u , t) →
    cong (pos n ℤ[ Stable ]·_) (sym t) ∙ sym (multiply Stable (fst E u) n 2) ∙ e u }) (doubles v)

  odd : ImageExponent 45
  odd = reduce 45 (reduce 90 (reduce 180 image))
