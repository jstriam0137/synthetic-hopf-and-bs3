{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SignedCancellation where

-- Full loop-target cancellation for the constructed antipode.  The
-- connectedness hypothesis supplies only the necessary mere rebasing;
-- all chamber and higher-loop comparisons are retained before truncation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; EH)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
import Cubical.HITs.Pushout as PO
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.ChamberSpikeCoordinates as Chart
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.BS3.Octahedral.MovingSpikes as M
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.LowerGeometry.AntipodeCoordinates as A

private
  variable ℓ ℓ' : Level

open import SyntheticGeometry.BS3.LowerGeometry.CancellationKernel public

open import SyntheticGeometry.BS3.LowerGeometry.StandardCoordinates public

import SyntheticGeometry.BS3.LowerGeometry.NormalizedLoopCancellation as Normal
open import SyntheticGeometry.BS3.LowerGeometry.RebaseSphereCodes using (rebase-code)

module LoopTarget (V : Pointed ℓ) (connected : isConnected 2 (typ (Ω V))) where
  Loops = typ (Ω V)
  module Maps = A.Maps Loops using (Code; standard)
  module Codes = Coordinate Loops using (equivalence)
  module Normalized = Normal.LoopTarget V connected using (normalized)

  MapProperty : (F.Standard.ConeRealization → Loops) → Type ℓ
  MapProperty f = PT.∥ f ∘ A.Standard.antipode .fst ≡ sym ∘ f ∥₁
  CodeProperty : Maps.Code → Type ℓ
  CodeProperty c = MapProperty (Maps.standard c)

  abstract
    at-code : (c : Maps.Code) → CodeProperty c
    at-code = rebase-code refl connected CodeProperty (λ _ → PT.squash₁)
      (λ u → PT.∣ Normalized.normalized u ∣₁)

  standard-loop-norm : (f : F.Standard.ConeRealization → Loops) → MapProperty f
  standard-loop-norm f = subst MapProperty
    (secEq Codes.equivalence f) (at-code (invEq Codes.equivalence f))
