{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleReach where

-- Read sphere representatives in ΩS³ after lifting them into the
-- principal circle bundle and any sufficiently connected model of it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.MooreJamesCell using (R; b)

module From (n : ℕ) where
  private
    S = S₊ (3 + n)
    a = botᵣIso {A = S₊∙ 2} (3 + n)
    abstract
      represent : (x : π' (4 + n) (S₊∙ 3)) → T.∥ Σ[ c ∈ (S → L) ] Sphere.value (2 + n) c ≡ x ∥₁
      represent = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        T.∣ fst (Iso.inv a f) , Read.pointed (2 + n) (Iso.inv a f) ∙ cong ST.∣_∣₂ (Iso.sec a f) ∣₁

      section : (y : S → L) → T.∥ Σ[ z ∈ (S → R) ] fst ∘ z ≡ y ∥₁
      section y = Tr.rec T.squash₁ (λ p → T.∣ (λ x → y x , h p x) , refl ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
          (pt BT) (b (y (ptSn (3 + n))))))
        where
        P : S → Type₀
        P x = pt BT ≡ b (y x)
        h : P (ptSn (3 + n)) → (x : S) → P x
        h = sphereElim (2 + n) {A = P} (λ x → subst (λ d → isOfHLevel d (P x))
          (+-comm n 3) (isOfHLevelPlus n (isOfHLevelPath' 3 (Tr.isOfHLevelTrunc 4) _ _)))

  abstract
    reach : {X : Type₀} (i : X → R) → isConnectedFun (4 + n) i →
      (x : π' (4 + n) (S₊∙ 3)) →
      T.∥ Σ[ f ∈ (S → X) ] Sphere.value (2 + n) (fst ∘ i ∘ f) ≡ x ∥₁
    reach i conn x = T.rec T.squash₁ (λ { (c , e) →
      T.rec T.squash₁ (λ { (g , r) → T.map
        (λ f → fst ∘ f , cong (Sphere.value (2 + n))
          (cong (fst ∘_) (funExt (snd ∘ f)) ∙ r) ∙ e)
        (Dim.sphere (3 + n) (λ s → fiber i (g s)) (λ s → conn (g s))) }) (section c) })
      (represent x)
