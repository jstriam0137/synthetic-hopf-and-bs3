{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuDetectLift where

-- A Moore map with bottom of order eight detects the coextension
-- in π₁₁(ΩS⁵). The dimension of the Moore space lets us work entirely
-- on the second James stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesReading as J
open import MuDetect using (module M)
open import MuDetectBottom using (L)
import MuDetectDegree as D
import MuDetectHigher as H

private
  Y = Ω (S₊∙ 5)
  dim : Dim.Dimension ℓ-zero 8 (typ M.M)
  dim = Dim.pushout 7 (λ _ → tt) (fst M.degree) (Dim.sphere 7)
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))))) (Dim.weaken (Dim.sphere 7))

abstract
  lifted : (a : M.M →∙ Y) → PT.∥ Σ[ u ∈ (M.M →∙ J.stage) ] (J.read-word ∘∙ u ≡ a) ∥₁
  lifted a = PT.rec PT.squash₁ point (dim P (λ x →
    isConnectedFunSubtr 9 3 _ J.M.read-connected (fst a x)))
    where
    P : typ M.M → Type₀
    P x = fiber (fst J.read-word) (fst a x)
    point : ((x : typ M.M) → P x)
      → PT.∥ Σ[ u ∈ (M.M →∙ J.stage) ] (J.read-word ∘∙ u ≡ a) ∥₁
    point f = PT.map (λ p → ((λ x → fst (f x)) , cong fst p) ,
      →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → snd (f x)))
      (Dim.inhabited (isConnectedPath 1
        (isConnectedFunSubtr 2 10 _ J.M.read-connected (fst a (pt M.M))) (f (pt M.M))
        (pt J.stage , snd J.read-word ∙ sym (snd a))))

module On (e : GroupEquiv (ℤGroup/ 24) D.Y) (w : S₊∙ 11 →∙ M.M) (v : S₊∙ 10 →∙ S₊∙ 7)
  (eq : ∣ M.top ∘∙ w ∣₂ ≡ ∣ suspMap 9 v ∣₂) (order : ∣ suspMap 9 v ∣₂ ≡ D.With.mark e) where
  abstract
    nonzero : (a : M.M →∙ Y) → ¬ (pos 4 ℤ[ L ]· ∣ a ∘∙ M.bottom ∣₂ ≡ 1π' 7)
      → ¬ (∣ a ∘∙ w ∣₂ ≡ 1π' 11)
    nonzero a nz p = PT.rec Empty.isProp⊥ (λ { (u , q) →
      H.On.nonzero e w v eq order u
        (λ r → nz (cong (λ z → pos 4 ℤ[ L ]· ∣ z ∣₂)
          (cong (_∘∙ M.bottom) (sym q) ∙ ∘∙-assoc J.read-word u M.bottom) ∙ r))
        (cong ∣_∣₂ (sym (∘∙-assoc J.read-word u w) ∙ cong (_∘∙ w) q) ∙ p) }) (lifted a)
