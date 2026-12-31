{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SmashSquareAction where

-- The two different norm obstructions force the smash square
-- of every S¹⁷ → S¹⁰ to kill every twice-looped class from S²¹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; ua∙; const∙)
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation using (setTruncIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import TwoComponents using (from; Two)
open import StableStems.ClassicalLow using (first)
open import NormNaturality using (Involution; module Along)
open import SmashCell using () renaming (module Seventeen to O)
open import SmashCell using () renaming (module Ten to E)
import SmashNorm
import SmashOdd
import SmashEven
import TurnGenerator
import KilledTrack

Y = S₊∙ 21
W = Ω Y

module Condition (X : Pointed₀) where
  module A = SmashNorm.At X W
  Small = Two (A.P∙ →∙ Ω W)
  Clear = (g : A.M) → Involution.Clear A.orbit g
  Witness = Involution.Witness A.orbit

module Hit (X : Pointed₀) {B : Type₀} (f : typ X → B) where
  module P = SmashNorm.Pair X f W
  module K = KilledTrack.At P.A.P∙ P.square Y
  module A = Condition X
  module C = Condition (B , f (pt X))

  abstract
    kill : A.Clear → C.Small → C.Witness →
      (u : P.C.P∙ →∙ Ω W) → PT.∥ K.pre u ≡ const∙ _ _ ∥₁
    kill good small (g , p , n) = K.kill small _ _ n
      (Along.backward P.compatible g p (good (P.pre g) (Along.send P.compatible g p)))

private
  module L = SmashOdd.At W using (clear)
  module R = SmashEven.At W using (module S; detect)

  abstract
    space : R.S.P∙ ≡ S₊∙ 20
    space = ua∙ (compEquiv (isoToEquiv E.comparison) (fst E.SphereB.chart))
      (snd E.SphereB.chart)

    bound : Two (S₊∙ 20 →∙ Ω W)
    bound = from (compEquiv
      (isoToEquiv (setTruncIso (compIso ΩSuspAdjointIso ΩSuspAdjointIso)))
      (invEquiv (fst (first 18))))

    exact : Condition.Witness (S₊∙ 10)
    exact = subst Condition.Witness (ua∙ (fst E.SphereA.chart) (snd E.SphereA.chart))
      (R.detect TurnGenerator.obstruction)

    small : Condition.Small (S₊∙ 10)
    small = subst Condition.Small (ua∙ (fst E.SphereA.chart) (snd E.SphereA.chart))
      (subst (λ X → Two (X →∙ Ω W)) (sym space) bound)

    clear : Condition.Clear (S₊∙ 17)
    clear = subst Condition.Clear (ua∙ (fst O.SphereA.chart) (snd O.SphereA.chart)) L.clear

module At (f : S₊∙ 17 →∙ S₊∙ 10) where
  module H = Hit (S₊∙ 17) (fst f)
  module P = H.P

  abstract
    kill : (u : P.C.P∙ →∙ Ω W) → PT.∥ H.K.pre u ≡ const∙ _ _ ∥₁
    kill = H.kill clear
      (subst (λ y → Condition.Small (S₊ 10 , y)) (sym (snd f)) small)
      (subst (λ y → Condition.Witness (S₊ 10 , y)) (sym (snd f)) exact)
