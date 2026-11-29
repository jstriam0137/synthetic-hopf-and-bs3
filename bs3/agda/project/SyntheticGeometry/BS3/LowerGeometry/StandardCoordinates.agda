{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.StandardCoordinates where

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

module Coordinate {ℓ : Level} (Y : Type ℓ) where
  module Maps = A.Maps Y using (Code; standard; standard-antipode; reverse-code)
  open Maps

  precompose : Iso (N.NumericCone → Y) (F.Standard.ConeRealization → Y)
  Iso.fun precompose h = h ∘ A.uncoordinate
  Iso.inv precompose h = h ∘ A.coordinate
  Iso.sec precompose h = funExt λ x → cong h (substSubst⁻ P.Realization A.coordinate-path x)
  Iso.ret precompose h = funExt λ x → cong h (subst⁻Subst P.Realization A.coordinate-path x)

  abstract
    standard-is-equiv : isEquiv standard
    standard-is-equiv = compEquiv (Chart.Maps.coordinate-equiv Y) (isoToEquiv precompose) .snd

  equivalence : Code ≃ (F.Standard.ConeRealization → Y)
  equivalence = standard , standard-is-equiv

  natural : {Z : Type ℓ} (f : Y → Z) (y : Y) (u : Path (y ≡ y) refl refl)
    → f ∘ standard (y , u) ≡ A.Maps.standard Z (f y , cong (cong f) u)
  natural f y u = cong (_∘ A.uncoordinate)
    (spike-natural N.presentation A.root-select f y u)

