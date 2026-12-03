{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiberNullDifference where

-- Changing a specified nullhomotopy changes the class of the actual
-- pointed lift by the LES image of the loop between the two nulls.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose-path)
open import HopfInvariantOne.Geometry.CofiberCounit using (nullhomotopy-at-basepoint)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.FiberLoopAction as Action

private variable ℓ : Level

module Construction {K P T : Pointed ℓ} (k : K →∙ P) (u : T →∙ K)
  (left-null right-null : k ∘∙ u ≡ const∙ T P) where

  module A = Action.Construction k
  left-lift = Lift.PointedLift.pointed-lift k u left-null
  right-lift = Lift.PointedLift.pointed-lift k u right-null
  comparison = Iso.fun (ΩfunExtIso T P) (sym left-null ∙ right-null)

  private
    lhs rhs : (t : typ T) → k .fst (u .fst t) ≡ pt P
    lhs t i = left-null i .fst t
    rhs t i = right-null i .fst t
    U = cong (k .fst) (u .snd) ∙ k .snd
    adjust : Path (typ A.Double) (u .fst (pt T) , lhs (pt T) , rhs (pt T)) (u .fst (pt T) , U , U)
    adjust i = u .fst (pt T) , nullhomotopy-at-basepoint (k ∘∙ u) left-null i ,
      nullhomotopy-at-basepoint (k ∘∙ u) right-null i
    follow : Path (typ A.Double) (u .fst (pt T) , U , U) (pt A.Double)
    follow i = u .snd i , w , w
      where w = compPath-filler' (cong (k .fst) (u .snd)) (k .snd) (~ i)

  triple : T →∙ A.Double
  triple .fst t = u .fst t , lhs t , rhs t
  triple .snd = adjust ∙ follow

  left-square : A.L ∘∙ triple ≡ left-lift
  left-square = ΣPathP (refl , sym (rUnit (cong (A.L .fst) (adjust ∙ follow)))
    ∙ cong-∙ (A.L .fst) adjust follow)
  right-square : A.R ∘∙ triple ≡ right-lift
  right-square = ΣPathP (refl , sym (rUnit (cong (A.R .fst) (adjust ∙ follow)))
    ∙ cong-∙ (A.R .fst) adjust follow)

  comparison-square : A.delta ∘∙ triple ≡ comparison
  comparison-square = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ t →
    sym (cong-∙ (λ h → h .fst t) (sym left-null) right-null))

  formula : (n : ℕ) (x : πAb n T .fst)
    → πAbMap n right-lift .fst x ≡ AbGroupStr._+_ (πAb n (fiber∙ k) .snd)
        (πAbMap n left-lift .fst x) (πAbMap n (boundary k) .fst (πAbMap n comparison .fst x))
  formula n x = sym (map-compose-path n A.R triple right-lift right-square x)
    ∙ A.Difference.formula n (πAbMap n triple .fst x)
    ∙ cong₂ (AbGroupStr._+_ (πAb n (fiber∙ k) .snd))
      (map-compose-path n A.L triple left-lift left-square x)
      (cong (πAbMap n (boundary k) .fst)
        (map-compose-path n A.delta triple comparison comparison-square x))
