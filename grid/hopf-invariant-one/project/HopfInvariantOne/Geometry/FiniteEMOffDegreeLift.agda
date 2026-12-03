{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMOffDegreeLift where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coordinates
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap; module FiberLES)

module At {X : Pointed₀} {L : EM.EMCoordinates} (obs : EM.Observations X L) (n : ℕ)
  (off : (j : Fin (EM.EMCoordinates.count L)) → ¬ (EM.EMCoordinates.degree L j ≡ 2 + n)) where
  private
    module S = EM.Stage obs using (q; projection; next)
    module F = FiberLES S.q using (projection-is-actual-map; kernel-forward; forward)
    coords = Coordinates.Coordinates.product-equivalence L n
  product-prop : (x y : πAb n (EM.EMProduct L) .fst) → x ≡ y
  product-prop x y = isoFunInjective (equivToIso (coords .fst)) _ _
      (funExt λ j → funExt λ p → Empty.rec (off j p))
  lift : (x : πAb n X .fst) →
    PT.∥ Σ[ y ∈ πAb n S.next .fst ] (πAbMap n S.projection .fst y ≡ x) ∥₁
  lift x = PT.map (λ { (y , p) → y , sym (funExt⁻ (F.projection-is-actual-map n) y) ∙ p })
    (F.kernel-forward n x (product-prop _ _))
