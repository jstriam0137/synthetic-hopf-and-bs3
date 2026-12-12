{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveTenLift where

-- Every class in degree ten modulo three on the classifying space
-- of the circle lifts to integral cohomology. Only CP⁵ is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base using (coHomK)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; total)
import StemSeven.CubeGenerator as C
open import StemSeven.TenCoefficient using (reduction₁₀)
open import StemSeven.PowerCoefficients using (T₁₀; l₁₀; module D₁₀)

private
  D : ℕ → Type₀ → Type₁
  D = Dim.Dimension ℓ-zero
  unit : (n : ℕ) → D n Cubical.Data.Unit.Unit
  unit 0 = Dim.unit
  unit (suc n) = Dim.weaken (unit n)

  abstract
    dim₄ : D 8 (CP.HP 4)
    dim₄ = Dim.along-equiv (invEquiv (CP.Successor.successor 3))
      (Dim.pushout 7 (CP.projection 3) (λ _ → tt)
        (Dim.along-equiv (invEquiv (total 3)) (Dim.sphere 7))
        (Dim.weaken (Dim.weaken C.dimension)) (unit 8))

    dim₅ : D 10 (CP.HP 5)
    dim₅ = Dim.along-equiv (invEquiv (CP.Successor.successor 4))
      (Dim.pushout 9 (CP.projection 4) (λ _ → tt)
        (Dim.along-equiv (invEquiv (total 4)) (Dim.sphere 9))
        (Dim.weaken (Dim.weaken dim₄)) (unit 10))

    conn : isConnectedFun 12 (CP.classifier 5)
    conn b = Tr.rec isPropIsContr (λ p → subst (λ u → isConnected 12 (fiber (CP.classifier 5) u)) p
      (isConnectedRetractFromIso 12 e
        (isConnectedRetractFromIso 12 (equivToIso (total 5)) (sphereConnected 11))))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) b))
      where
      e : Iso (fiber (CP.classifier 5) (pt BT)) (CP.Total 5)
      Iso.fun e (v , r) = v , sym r
      Iso.inv e (v , r) = v , sym r
      Iso.sec e _ = refl
      Iso.ret e _ = refl

Integral : (typ BT → typ T₁₀) → Type₀
Integral f = Σ[ g ∈ (typ BT → coHomK 10) ] ((x : typ BT) → fst D₁₀.op (g x) ≡ f x)

abstract
  integral : (f : typ BT → typ T₁₀) → PT.∥ Integral f ∥₁
  integral f = PT.map build (dim₅ (λ x → fiber (fst D₁₀.op) (f (fst x))) (λ x → reduction₁₀ _))
    where
    i : Iso (typ BT → coHomK 10) (CP.HP 5 → coHomK 10)
    i = elim.isIsoPrecompose (CP.classifier 5) 12 (λ _ → coHomK 10 , Tr.isOfHLevelTrunc 12) conn
    build : ((x : CP.HP 5) → fiber (fst D₁₀.op) (f (fst x))) → Integral f
    build a = g , Iso.inv (elim.isIsoPrecompose (CP.classifier 5) 11
      (λ t → (fst D₁₀.op (g t) ≡ f t) , Cubical.Foundations.HLevels.isOfHLevelPath' 11 l₁₀ _ _)
      (isConnectedFunSubtr 11 1 _ conn))
      (λ x → cong (fst D₁₀.op) (funExt⁻ (Iso.sec i (λ z → fst (a z))) x) ∙ snd (a x))
      where
      g : typ BT → coHomK 10
      g = Iso.inv i (λ z → fst (a z))
