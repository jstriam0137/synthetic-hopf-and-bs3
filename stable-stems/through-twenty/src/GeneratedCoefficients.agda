{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module GeneratedCoefficients where

-- The finite-span criterion is the subgroup case of the more
-- general coefficient-splitting argument.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import FiniteApproximations using (Approx)
open import LoopCoefficients using (Ab)
open import GeneratedFrames using (Generated; module In)
import SpanLift
import SplitCoefficients

module At (V : Ab) (n : ℕ) where
  private
    open In V
    spans = SpanLift.frames Frame space read initial clear adjoin
    module L = SplitCoefficients.At V (SpanLift.refine spans) n

  generated : {X : Type} → Approx (3 + n) X → (u : X → EM V n) →
    isConnectedFun (2 + n) u → Generated V
  generated small u c = T.rec T.squash₁ (λ { (i , g , p) →
    complete i (λ x → T.∣ g x , p x ∣₁) }) (L.recover small u c)
