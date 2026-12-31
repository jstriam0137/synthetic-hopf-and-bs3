{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSevenExact where

-- Binary exactness at S⁷. The incoming connecting group has
-- exponent 504, so one division by two suffices on this diagonal.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms
open import SevenRestriction using (encode; u)
open import SevenFibreHopf using (H)
open import SixteenSevenAxis using (module Cup)
open import SixteenSixExact using (A₆)
open import SixteenSixExponent using (A₇)
open import SixteenSixDouble using (E₆)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import ElevenStability using (Stable)
open import ThreeByThree using (Period)
import SixBinaryHalves
import BinaryEHPKernel
import ElevenComplete
open IsGroupHom

private
  abstract
    previous : (x : fst Stable) → Period 504 Stable x
    previous x = T.rec (S.squash₂ _ _) (λ c → Chart.period 503 Stable c x)
      (ElevenComplete.Stable.cyclic 0)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  private
    module J = SixBinaryHalves.On h p
    module U = BinaryEHPKernel.At.On (S₊∙ 6) (S₊∙ 12) h J.D.j (λ _ → refl) 20
    module W = U.With J.cancel 3 31 previous

  abstract
    exact : (x : fst A₇) → Period 2 A₇ x → isInKer (H h 21) x → isInIm E₆ x
    exact x q r = W.descend 1 (inverse 63 2 32 1 refl) x r T.∣ 1π' 22 , pres1 (snd E₆) ∙ sym q ∣₁

    killed : (x : fst A₆) → isInKer (H h 21) (fst E₆ x)
    killed = U.J.annihilate
