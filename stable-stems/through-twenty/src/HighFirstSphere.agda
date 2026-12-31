{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HighFirstSphere where

-- Twenty-four cohomology suspensions evaluate the first reduced
-- power on a spherical class times an Euler class of degree two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import StemSeven.LineCartan as Line using (pointed; inject; twocube)
open import StemSeven.ReducedPower using (ThreeLaw; module With)
open import StemSeven.ReducedPowerLoops using (step)
open import SphericalReduction using (coefficient; three; descend; reduce)
open import TernaryCoefficientTower using (module Coeff; iterate)
open import RaiseFirstPower using (down; Loops)
open import HighFirstPower using (Z; W; module Base; module B; raise₉)
open import TernaryCartan using (module C)
import StemSeven.SphericalCartan as S
import StemSeven.ReducedPowerLoops as R
import StemSeven.CubeReduction as Cube
import HighFirstPower as H
import SpherePowerReadout
import FourthMixed
import ReducedFourthPower

module D = Coeff C.next
module Six = Coeff (iterate 5 3 (iterate 8 22 B.next))
private
  opaque
    unfolding iterate
    same : Coeff.op (iterate 5 24 C.next) ≡ Six.op
    same = refl

  abstract
    reduction : reduce 24 5 D.op ≡ Six.op
    reduction = coefficient 23 5 C.next ∙ same

module At (h : ThreeLaw) where
  module A = H.On h
  module F = FourthMixed.At h
  private
    u : coHomK-ptd 26 →∙ Z
    u = A.power ∘∙ ReducedFourthPower.R.primary

    abstract
      integral : u ≡ step 26 A.operation
      integral = pointed _ _ λ x → cong (fst A.power) (ReducedFourthPower.R.raw x) ∙ A.on-integral x

    module Input = SpherePowerReadout.Initial h (Loops 22 W) (iterate 8 22 B.next)
      raise₉ (pointed (raise₉ ∘∙ inject) Base.op (λ _ → refl)) (down 22 A.operation) A.normalization
    module Output = SpherePowerReadout.Read W u D.op A.operation integral Six.op reduction Input.value

  abstract
    sphere : (a : S₊ 24) (x : coHomK 2) → F.op (S.cup 23 1 a x)
      ≡ fst D.op (S.cup 23 5 a (twocube x))
    sphere = Output.sphere
