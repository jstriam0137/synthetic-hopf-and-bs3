{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.PlaneCofiber where

-- A cofiber presentation of the actual BAut(Bool) triple-join plane.
-- The marked two-point classifier is contracted by Cubical's proved
-- pointed-Bool classification, not by a chosen global orientation.

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Join as Join
import Cubical.HITs.Pushout as Pushout
open import Cubical.HITs.RPn.Base using (2-EltPointed₀; isContr-2-EltPointed)
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.SigmaConstructions using (module SigmaJoin)

Marked : Type₁
Marked = Σ TwoPointSets fst

private
  marked-reorder : Iso Marked 2-EltPointed₀
  marked-reorder .Iso.fun ((T , shape) , x) = T , x , shape
  marked-reorder .Iso.inv (T , x , shape) = (T , shape) , x
  marked-reorder .Iso.sec _ = refl
  marked-reorder .Iso.ret _ = refl

  old-contraction : isContr Marked
  old-contraction = isOfHLevelRespectEquiv 0 (invEquiv (isoToEquiv marked-reorder))
    isContr-2-EltPointed

marked-contractible : isContr Marked
marked-contractible .fst = two-point-origin , true
marked-contractible .snd z = isContr→isProp old-contraction (two-point-origin , true) z

module Product {ℓ : Level} (Q : TwoPointSets → Type ℓ) where
  private
    reorder : Iso (Σ Marked (Q ∘ fst)) (Σ[ T ∈ TwoPointSets ] (T .fst × Q T))
    reorder .Iso.fun ((T , t) , q) = T , t , q
    reorder .Iso.inv (T , t , q) = (T , t) , q
    reorder .Iso.sec _ = refl
    reorder .Iso.ret _ = refl

  marked-product : Q two-point-origin ≃ (Σ[ T ∈ TwoPointSets ] (T .fst × Q T))
  marked-product = compEquiv (invEquiv (Σ-contractFst marked-contractible)) (isoToEquiv reorder)

  marked-product-point : (q : Q two-point-origin)
    → marked-product .fst q ≡ (two-point-origin , true , q)
  marked-product-point q = refl

Square : TwoPointSets → Type₀
Square T = Join.join (T .fst) (T .fst)

Line : Type₁
Line = Σ TwoPointSets Square

cover : Square two-point-origin → Line
cover z = two-point-origin , z

PlaneCone : Type₁
PlaneCone = Pushout.Pushout cover (λ _ → tt)

private
  module JoinTotal = SigmaJoin fst Square
  module SquareProduct = Product Square

  edge-square : (z : Σ[ T ∈ TwoPointSets ] (T .fst × Square T))
    → JoinTotal.right z ≡ cover (invEq SquareProduct.marked-product z)
  edge-square z = sym (cong JoinTotal.right (secEq SquareProduct.marked-product z))

plane-as-cone : Plane ≃ PlaneCone
plane-as-cone = compEquiv JoinTotal.sigma-join-pushout
  (compEquiv (Pushout.symPushout JoinTotal.left JoinTotal.right)
    (Pushout.pushoutEquiv JoinTotal.right JoinTotal.left cover (λ _ → tt)
      (invEquiv SquareProduct.marked-product) (idEquiv Line)
      (isContr→≃Unit marked-contractible) (funExt edge-square) refl))
