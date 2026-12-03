{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedAbsoluteFirstClass where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInIm; IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H

module At (tower : TowerSix ℓ-zero) (n : ℕ) where
  private
    module T₆ = TowerSix tower using (i₁; i₂)
    module W = Shift.Window tower n using (source; geometric-d₂; module Differential)
    module S = W.Differential.SH using (Cycles; Homology; class; boundaryHom; class-zero→image; module Hg; module Zg)
    module T = W.Differential.TH using (module Hg)
    module E = LES.Sequence T₆.i₁ (2 + n) using (boundary; projection-boundary-zero; kernel-boundary)
    module N = LES.Sequence T₆.i₂ (suc n) using (boundary)
  open TowerSix tower using (X₁; i₁)
  module From (w : πAb (3 + n) X₁ .fst) where
    relative = E.boundary .fst w
    cycle : S.Cycles .fst
    cycle = relative , (LES.relative-first-as-boundary-projection (TowerSix.i₂ tower) i₁ (suc n) relative
      ∙ cong (N.boundary .fst) (E.projection-boundary-zero w) ∙ IsGroupHom.pres1 (N.boundary .snd))
    element = S.class cycle
    survives : W.geometric-d₂ .fst element ≡ T.Hg.0g
    survives = W.Differential.d2-boundary-zero cycle (E.projection-boundary-zero w)
    nonzero : isProp (H.ShortComplex.Incoming W.source .fst) → ¬ (isInIm (πAbMap (3 + n) i₁) w) → ¬ (element ≡ S.Hg.0g)
    nonzero small excluded eq = PT.rec (λ ()) (λ { (y , h) → excluded (E.kernel-boundary w
      (cong fst (sym h ∙ cong (S.boundaryHom .fst) (small y _) ∙ IsGroupHom.pres1 (S.boundaryHom .snd)))) })
      (S.class-zero→image cycle eq)
