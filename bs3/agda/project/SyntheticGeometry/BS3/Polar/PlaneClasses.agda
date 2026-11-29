{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.PlaneClasses where

-- The actual classifying map of RP² induces an equivalence on ordinary
-- degree-two cohomology classes.  Surjectivity is produced by the full
-- degree-two cofiber and the integral pinch; injectivity uses the real
-- connectivity of this map.  There is no false asphericity hypothesis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
import SyntheticGeometry.Cellular.LowerOrbit.Classes as Classes
import SyntheticGeometry.BS3.FiniteExtensions.ChartClassifier as Chart
import SyntheticGeometry.BS3.FiniteExtensions.ClassifyingRestriction as Restriction
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as H
import SyntheticGeometry.BS3.LowerGeometry.UniversalDoubleClass as Universal
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.Polar.PlanePinch as Pinch
import SyntheticGeometry.BS3.Polar.PlaneTwoClasses as Two
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

module At (w : Plane) (connected : isConnected 2 Plane)
  (chart : GroupIso (πGr 0 (Plane , w)) BoolGroup) where
  private
    module Classifier = Chart.Classifier (Plane , w) connected chart using (classify)
    module Sign = Restriction.Sign (Plane , w) connected chart using (pulled; nonzero)

    pulled-nonzero : ST.∣ Sign.pulled ∣₂ ≡ Two.zero → Empty.⊥
    pulled-nonzero same = PT.rec Empty.isProp⊥
      (λ h → Sign.nonzero (λ x → sym (funExt⁻ h x))) (Classes.class-path same)

    pinch-is-universal : ST.∣ Pinch.pinch ∣₂ ≡ ST.∣ Sign.pulled ∣₂
    pinch-is-universal = sym (Two.nonzero-is-pinch ST.∣ Sign.pulled ∣₂ pulled-nonzero)

  module Target {ℓ : Level} (Y : Pointed ℓ)
    (connected-Y : isConnected 3 (typ Y)) (level-Y : isOfHLevel 4 (typ Y)) where
    private
      module R = Restriction.Classifier.Classes (Plane , w) connected chart
        (typ Y) level-Y using (pull; injective)

    pull : ST.∥ (EM.EM₁ BoolGroup → typ Y) ∥₂ → ST.∥ (Plane → typ Y) ∥₂
    pull = R.pull

    onto : (a : ST.∥ (Plane → typ Y) ∥₂) → PT.∥ fiber pull a ∥₁
    onto = ST.elim (λ _ → isProp→isSet PT.squash₁)
      (λ f → PT.map make (Pinch.Factor.plane Y connected-Y level-Y f))
      where
      make : {f : Plane → typ Y}
        → (Σ[ g ∈ (K.K → typ Y) ] ((x : Plane) → g (Pinch.pinch x) ≡ f x))
        → fiber pull ST.∣ f ∣₂
      make (g , h) = ST.∣ g ∘ Universal.universal ∣₂ ,
        cong (ST.map (λ k → g ∘ k)) (sym pinch-is-universal)
          ∙ cong ST.∣_∣₂ (funExt h)

    equivalence : isEquiv pull
    equivalence .equiv-proof a = center , fiber-prop center
      where
      fiber-prop : isProp (fiber pull a)
      fiber-prop (x , p) (y , q) = Σ≡Prop (λ _ → ST.squash₂ _ _)
        (R.injective x y (p ∙ sym q))
      center : fiber pull a
      center = PT.rec fiber-prop (λ x → x) (onto a)

  classes : ∀ {ℓ} (A : AbGroup ℓ)
    → isEquiv (H.pull (Classifier.classify .fst) (EM∙ A 3) .fst)
  classes A = Target.equivalence (Ω (EM∙ A 3))
    (isConnectedPath 3 (isConnectedEM 3) _ _) (hLevelEM A 3 _ _)
    where open import Cubical.Homotopy.Loopspace using (Ω)
