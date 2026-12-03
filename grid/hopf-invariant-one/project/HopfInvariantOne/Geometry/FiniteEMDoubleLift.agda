{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMDoubleLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.EMHomotopySupport as Support
import HopfInvariantOne.Geometry.FiniteProductHomotopy as Product
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap; module FiberLES)

private
  DoubleZero : AbGroup ℓ-zero → Type₀
  DoubleZero A = (x : A .fst) → AbGroupStr._+_ (A .snd) x x ≡ AbGroupStr.0g (A .snd)

  transfer : {G H : AbGroup ℓ-zero} → AbGroupEquiv G H → DoubleZero H → DoubleZero G
  transfer e dz x = isoFunInjective (equivToIso (e .fst)) _ _
    (IsGroupHom.pres· (e .snd) x x ∙ dz (e .fst .fst x) ∙ sym (IsGroupHom.pres1 (e .snd)))
  scalar : DoubleZero ℤ/2
  scalar = ℤ/2-elim refl refl

  coefficient : (n d : ℕ) → DoubleZero (πAb n (EM∙ ℤ/2 d))
  coefficient n d = transfer (Support.Support.EM-supported-equivalence ℤ/2 n d)
    (λ a → funExt λ h → scalar (a h))

all-coordinates : (n : ℕ) (L : EM.EMCoordinates) → DoubleZero (πAb n (EM.EMProduct L))
all-coordinates n L = transfer (Product.Homotopy.equivalence (λ j → EM∙ ℤ/2 (d j)) n)
  (λ a → funExt λ j → coefficient n (d j) (a j))
  where d = EM.EMCoordinates.degree L

module At {X : Pointed₀} {L : EM.EMCoordinates} (obs : EM.Observations X L) (n : ℕ) where
  private
    module S = EM.Stage obs using (next; q; projection)
    module E = FiberLES S.q using (kernel-forward; forward; projection-is-actual-map)
    module H = AbGroupStr (πAb n X .snd)

  double-lift : (x : πAb n X .fst) →
    PT.∥ Σ[ y ∈ πAb n S.next .fst ] (πAbMap n S.projection .fst y ≡ H._+_ x x) ∥₁
  double-lift x = PT.map (λ { (y , h) → y , sym (funExt⁻ (E.projection-is-actual-map n) y) ∙ h })
    (E.kernel-forward n (H._+_ x x)
      (IsGroupHom.pres· (E.forward n .snd) x x ∙ all-coordinates n L (E.forward n .fst x)))
