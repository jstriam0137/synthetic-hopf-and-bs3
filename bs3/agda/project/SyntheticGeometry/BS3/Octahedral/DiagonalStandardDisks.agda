{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalStandardDisks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; _≟_; true≢false; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (other; other-index; other-retraction)
import SyntheticGeometry.Cellular.CapLabels as C
open import SyntheticGeometry.Cellular.FlagSubcomplex
open import SyntheticGeometry.BS3.Octahedral.Consensus
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.DiagonalColor
open import SyntheticGeometry.BS3.Octahedral.CapCoordinates using (diagonal-keep; diagonal-cap-contractible)

import SyntheticGeometry.BS3.Octahedral.DiagonalKeep as Keep
open import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction

DiagonalDiskProperty : (A Side : Type) (L : A → Type)
  → ((i : A) → L i ≃ Side) → Type
DiagonalDiskProperty A Side L k = (fi : Counted A) (inh : PT.∥ A ∥₁)
  (fo : (m : A) → Counted (S.OtherAxis A m))
  (io : (m : A) → PT.∥ S.OtherAxis A m ∥₁)
  (decide : Discrete Side) (s : Side)
  → isContr (Subcomplex.Realization (F.Signed.presentation A L)
    (C.keep decide (Coloring.color A L Side fi inh fo io decide (λ i → fst (k i))) s))

abstract
  standard-disks : DiagonalDiskProperty S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool)
  standard-disks fi inh fo io decide = subst
    (λ dec → (s : Bool) → isContr (Subcomplex.Realization F.Standard.presentation
      (C.keep dec (Coloring.color S.Axis (λ _ → Bool) Bool fi inh fo io dec (λ _ b → b)) s)))
    (isPropDiscrete _≟_ decide) (Keep.Standard.disks fi inh fo io)
  

