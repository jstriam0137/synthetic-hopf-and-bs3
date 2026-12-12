{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedProjectiveMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
import Cubical.HITs.PropositionalTruncation as PT
import TorusSmallRestriction as Small
import CayleyDicksonTorusRestriction as Restricted
import CayleyDicksonProjectiveCofiber as Plane
import CayleyDicksonPlaneExtension as Test
import MixedProjectiveMapDimension as Dim

module CP = Dim.CP
module Q = Plane.Q

X = CP.HP 3
M = X × S₊ 2

-- Tensor product of the two integer lines, in the chosen EM model of BT.
tensor : M → typ Small.BT
tensor (x , z) = _+ₖ_ {G = ℤAbGroup} {n = 2} (CP.classifier 3 x) (Small.model z)

classifier : M → Restricted.S.BS3
classifier m = fst Restricted.S.Torus.maximal-torus (tensor m)

PlaneLift : Type₁
PlaneLift = Σ[ k ∈ (M → Q.HP 2) ] ((m : M) → Q.classifier 2 (k m) ≡ classifier m)

abstract
  plane-lift : PT.∥ PlaneLift ∥₁
  plane-lift = PT.map (λ h → (λ m → fst (h m)) , λ m → snd (h m))
    (Dim.At.product (ℓ-suc ℓ-zero) (λ m → fiber (Q.classifier 2) (classifier m))
      (λ m → isConnectedFunSubtr 9 3 (Q.classifier 2) (Restricted.S.classifier-connected 2) (classifier m)))

module Given (ext : Test.Extension) where
  -- Keep the lift and classifier homotopy alongside the mixed map.
  mixed : (k : PlaneLift) → M → typ (Ω (S₊∙ 5))
  mixed k m = fst ext (fst k m)

  map-exists : PT.∥ Σ[ k ∈ PlaneLift ] Σ[ h ∈ (M → typ (Ω (S₊∙ 5))) ]
    ((m : M) → h m ≡ fst ext (fst k m)) ∥₁
  map-exists = PT.map (λ k → k , mixed k , λ _ → refl) plane-lift
