{-# OPTIONS --safe --cubical --lossy-unification #-}
module StemThree.OffDegreeProjection where

-- Candidate: a fibre projection has trivial kernel on pi_(n+2)
-- when the target observation product has trivial pi_(n+3).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMOffDegreeLift as Off
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap; module FiberLES)

module At {X : Pointed₀} {L : EM.EMCoordinates} (obs : EM.Observations X L) (n : ℕ)
  (off : (j : Fin (EM.EMCoordinates.count L)) → ¬ (EM.EMCoordinates.degree L j ≡ 2 + suc n)) where
  module S = EM.Stage obs
  module F = FiberLES S.q
  module O = Off.At obs (suc n) off
  private
    z = AbGroupStr.0g (πAb (suc n) (EM.EMProduct L) .snd)
    H = πAb n S.next
  injective : isInjective (πAbMap n S.projection)
  injective x p = PT.rec (AbGroupStr.is-set (H .snd) _ _)
    (λ { (v , q) → sym q ∙ cong (F.boundary n .fst) (O.product-prop v z)
      ∙ IsGroupHom.pres1 (F.boundary n .snd) })
    (F.kernel-projection n x (funExt⁻ (F.projection-is-actual-map n) x ∙ p))
