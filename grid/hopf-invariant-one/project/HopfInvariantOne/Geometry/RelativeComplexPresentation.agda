{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeComplexPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.FiniteEMRelativeComplex as E
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as S
import HopfInvariantOne.Comparison.Homology as H

module At {X : Pointed₀} {L M N : EMCoordinates} (a : Observations X L) (b : Observations (Stage.next a) M)
  (c : Observations (Stage.next b) N) (n : ℕ) where
  source = S.RelativeComplex.complex (Stage.projection c) (Stage.projection b) (Stage.projection a) n
  target = E.First.Second.Third.complex a b c n
  private
    map : H.ChainMap source target
    map .H.ChainMap.onIncoming = idGroupHom
    map .H.ChainMap.onMiddle = idGroupHom
    map .H.ChainMap.onOutgoing = idGroupHom
    map .H.ChainMap.incoming-square _ = refl
    map .H.ChainMap.outgoing-square _ = refl
  equivalence : AbGroupEquiv (H.Construction.Homology source) (H.Construction.Homology target)
  equivalence = H.Induced.homology-equivalence map (λ _ p → p) (λ x → PT.∣ x , refl ∣₁) (λ x → PT.∣ x , refl ∣₁) (λ _ p → p)
