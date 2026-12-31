{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenMoorePinch where

-- The suspended half factors through an η product on S¹⁹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import SuspendedCofiber using (module Adjunction)
open import SuspensionComposition using (module Along; iterate; raise)
open import ReadSuspensions using (on-map)
import StemSeven.EtaPre as Pre
open import LowProducts using (η)
import MooreUnitPair as P
import MooreEtaHalf as Half
import EighteenMooreExtension as R
import SuspendedExtensionFactor as Factor
open ST using (∣_∣₂)
open Adjunction

module M = R.Into (S₊∙ 17)
first = iterate 32 16 2
last = iterate 34 16 2
X = S₊∙ 19
η₃₆ = raise 12 11 24 (η 9)
read = Pre.With.At.by (raise 12 11 23 (η 9)) X

abstract
  projected : (q : Half.Symbol.Right) →
    ∣ up∙ 24 P.top ∘∙ up∙ 24 (Half.candidate q) ∣₂ ≡ ∣ η₃₆ ∣₂
  projected q = cong ∣_∣₂ (sym (up∙-composition 24 P.top (Half.candidate q))
      ∙ cong (up∙ 24) (Half.top q))
    ∙ sym (Along.computes 12 11 24 (η 9)) ∙ on-map 12 11 24 (η 9)
