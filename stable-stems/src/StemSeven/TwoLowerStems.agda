{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TwoLowerStems where

-- Five local hypotheses suffice for both computations. They refer
-- only to spheres of dimension at most six as targets.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.LowerStableStems using (Fourth; Fifth; Sixth)
open import StemSeven.LowerLift public using (Eight; Nine)
open import StemSeven.SquareTests public using (Four; Five; Six; Spans)
import StemSeven.LowerLift as L
import StemSeven.SquareTests as H
import StemSeven.LowerRims as R
import StemSeven.FourthThrough as F

private
  E₇ = F.At.E 6 11
  E₇' = F.At.E 6 12
  abstract
    up : isSurjective E₇
    up = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 11 6) f)

    up' : isSurjective E₇'
    up' = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 12 6) f)

abstract
  lift-five : Four → Spans → isSurjective (F.Four.E 8)
  lift-five a b = compSurjective R.A.E (compGroupHom (compGroupHom H.E₅ H.E₆) E₇) (H.onto-A a)
    (compSurjective (compGroupHom H.E₅ H.E₆) E₇ (H.twice b) up)

  lift-six : Four → Five → Six → isSurjective (F.Four.E 9)
  lift-six a b c = compSurjective R.B.E (compGroupHom R.C.E (compGroupHom R.D.E E₇')) (H.onto-B a)
    (compSurjective R.C.E (compGroupHom R.D.E E₇') (H.onto-C b)
      (compSurjective R.D.E E₇' (H.onto-D c) up'))

module On (q : Map) (s : Chart q) where
  abstract
    fifth : Fourth → Eight → Four → Spans → Fifth
    fifth f e a b = L.On.fifth q s f e (lift-five a b)

    sixth : Nine → Four → Five → Six → Sixth
    sixth n a b c = L.On.sixth q s n (lift-six a b c)

    both : Fourth → Eight → Nine → Four → Five → Six → Fifth × Sixth
    both f e n a b c = fifth f e a (snd c) , sixth n a b c
