{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleStableImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- Evaluating a circle-bundle representative after suspension factors
-- E¹² through the thirteenfold suspension of the sixteen-skeleton.
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import SuspensionComposition using (iterate; module Along)
open import EightIncidence using (Model; stages)
open import CircleLayer using (S)
import CircleReach
import CircleAssembly
import SuspendedClasses
import LongCircleTest
open import NuConeExact using (bottom)

G = π'Gr 15 (S₊∙ 3)
E = iterate 15 2 12

private
  eval : Susp L → S₊ 3
  eval north = north
  eval south = north
  eval (merid u i) = u i

  abstract
    unbased : (v : S₊ 15 → L) → Sphere.value 14 v ≡ ST.∣ (eval ∘ suspFun v , refl) ∣₂
    unbased v = Tr.rec (ST.squash₂ _ _) (λ p →
      Read.pointed 14 (v , p) ∙ SuspendedClasses.pointed (isConnectedSubtr 3 1 (sphereConnected 3))
        (botᵣ {A = S₊∙ 2} 15 (v , p)) (eval ∘ suspFun v , refl)
        (funExt λ { north → refl ; south → refl ; (merid x i) → refl }))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))
        (v (ptSn 15)) refl))

module Via {X : Type₀} (h : X → L)
    (reach : (x : fst G) → T.∥ Σ[ v ∈ (S₊ 15 → X) ] Sphere.value 14 (h ∘ v) ≡ x ∥₁) where
  f : S X →∙ S₊∙ 15
  f = up 12 (eval ∘ suspFun h) , refl
  send = π'∘∙Hom 27 f

  abstract
    check : (v : S₊ 15 → X) →
      fst send ST.∣ (up 13 v , refl) ∣₂ ≡ fst E (Sphere.value 14 (h ∘ v))
    check v = sym (cong (fst E) (unbased (h ∘ v))
      ∙ Along.computes 15 2 12 (eval ∘ suspFun (h ∘ v) , refl)
      ∙ SuspendedClasses.pointed (isConnectedSubtr 3 13 (sphereConnected 15))
        (Along.ordinary 15 2 12 (eval ∘ suspFun (h ∘ v) , refl))
        (f ∘∙ (up 13 v , refl))
        (cong (λ w → up 12 (eval ∘ w)) (compose 1 h v)
          ∙ compose 12 (eval ∘ suspFun h) (suspFun v)))

    factors : (x : fst G) → isInIm send (fst E x)
    factors x = T.map (λ { (v , p) → ST.∣ (up 13 v , refl) ∣₂ , check v ∙ cong (fst E) p }) (reach x)

module On (s : Model) where
  module A = LongCircleTest.At s
  module R = Via A.project (CircleReach.From.reach 12 A.to-R (isConnectedFunSubtr 16 1 A.to-R A.covers))
  abstract
    image : ImageBound 4608 (fst E)
    image = image-via (fst E) (fst R.send) R.factors (source-bound (fst R.send) (CircleAssembly.On.eight s))

abstract
  image : ImageBound 4608 (fst E)
  image = T.rec (isPropImageBound _ _) On.image stages

  into-cone : ImageBound 4608 (fst bottom ∘ fst E)
  into-cone = image-postcompose (fst E) (fst bottom) image
