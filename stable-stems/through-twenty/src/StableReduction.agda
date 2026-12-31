{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableReduction where

-- Stable mod-two cohomology on K(ℤ,n) is generated through
-- reduction. Pullback by the integral Bockstein is injective,
-- since doubling acts trivially on stable binary classes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
import Cubical.Algebra.Group.MorphismProperties as Morph
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.Properties using (ΩKn+1→Kn-refl; isConnectedKn)
open import LoopFiberBoundary using (proj)
import IntegralReductionFibre
import StablePrimitiveClass as Primitive
open IsGroupHom

open import StableReductionChart using (H; module Range; module Convert; module Image)

module At (k d : ℕ) (bound : suc d ≤ suc k + suc k)
  (wide : 3 + d ≤ suc (suc k) + suc (suc k)) where
  module R = IntegralReductionFibre.At k
  module I = R.I
  open R using (β)
  private
    module A = R.A

    m = R.A.A.A.pow 2
    down : R.A.A.L ≃∙ coHomK-ptd (3 + k)
    down = isoToEquiv (invIso R.A.A.e) , ΩKn+1→Kn-refl (3 + k)
    module M = Range d k bound m (isConnectedSubtr (2 + k) 2 R.A.A.connected) (isConnectedSubtr (3 + k) 1 R.A.A.connected)
      using (injects)
    module P = Primitive.Loops (suc d) (suc k) (coHomK-ptd (4 + k)) (isConnectedSubtr (3 + k) 1 R.A.A.connected) wide
      using (zero)

  abstract
    detects : isInjective (H (suc d) β)
    detects = Convert.mono (suc d) (proj m) down (invEquiv∙ A.coefficient) (M.injects P.zero)

    generates : isSurjective (H d I.s)
    generates = Image.surject k d bound β R.e I.s
      (isConnectedSubtr (2 + k) 1 (isConnectedEM (2 + k)))
      (isConnectedSubtr (3 + k) 1 (isConnectedKn (2 + k))) detects R.reads
