{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontNull where

-- The low comparison endpoint has an actual m-nullhomotopy.
-- On its bottom sphere this follows from two stages of reach.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂; x₂)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
import StableTimeline
import TwentyRelativeDomain
open import ProbeWideMark using (W)

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import ProbeTopMismatch using (A; connected)
import ProbeSeventhSphere
import ProbeSphereReduction
import ProbeFrontPath
import BottomSphereRead

module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₂; X₃; X₅; o₃; module B₂; module B₃; module B₄)
  open ProbeFrontPath.Over t using (β; base; tail)
  open ProbeSeventhSphere.Over t using (Reach)
  open TwentyRelativeDomain.On false X₃ o₃ using (m)
  b : A →∙ X₃
  b = (λ x → fst (fst β x)) , cong fst (snd β)
  private
    d = compGroupHom (B₄.proj 59) (B₃.proj 59)
    pull : π' 60 X₃ → fst (H (S₊∙ 60) 60)
    pull = ST.rec squash₂ (λ h → ∣ m ∘∙ h ∣₂)
    abstract
      vanishes : (x : π' 60 X₅) → pull (fst d x) ≡ 0ₕ∙ 60
      vanishes = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
        (λ g → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60)
          (funExt λ y i → snd (fst (fst g y)) i (5 , tt))))

      sphere : Reach → (a : S₊∙ 60 →∙ A) → ∣ (m ∘∙ b) ∘∙ a ∣₂ ≡ 0ₕ∙ 60
      sphere reach a = cong ∣_∣₂ (∘∙-assoc m b a)
        ∙ T.rec (squash₂ ∣ m ∘∙ (b ∘∙ a) ∣₂ (0ₕ∙ 60))
          (λ { (x , e) → cong pull (sym e) ∙ vanishes x })
          (reach ∣ b ∘∙ a ∣₂ step)
        where
        step : ∣ B₂.S.projection ∘∙ (b ∘∙ a) ∣₂ ≡ 1π' 60
        step = ProbeSphereReduction.point (isConnectedSubtr 3 42 (fst (fst (snd (snd (x₂ t₂)))))
          ) _ (const∙ _ _) (funExt λ y → base (fst a y))

  abstract
    null : Reach → m ∘∙ b ≡ const∙ _ _
    null reach = BottomSphereRead.detect 59 connected (isHomogeneousEM {G = ℤ/2} 60)
      (hLevelEM ℤ/2 60) (m ∘∙ b) (sphere reach)

  on-W : Reach → (w : typ W) → fst m (fst (fst β (fst tail w))) ≡ pt (K 60)
  on-W reach w i = fst (null reach i) (fst tail w)
