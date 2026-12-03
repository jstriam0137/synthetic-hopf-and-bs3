{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveCupDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPi)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis; isSetℕ)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1∙; EM≃ΩEM+1; isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import HopfInvariantOne.Geometry.IteratedCoefficientEquivalence as Eq
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as Q
import HopfInvariantOne.Geometry.IteratedTruncatedSquare as T
import HopfInvariantOne.Geometry.ExternalCupBasisEntry as P
import HopfInvariantOne.Geometry.ExternalCupScalarColumn as S
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as B
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open PlusBis

module C = Eq.At RP.X ℤ/2Ring
module M = C.M

private
  base : (q : ℕ) (f : EM∙ ℤ/2 0 →∙ M.Mapping q) → ST.∣ f .fst fone ∣₂ ≡ RP.gen q → isEquiv (ST.map (f .fst))
  base q f gen = subst isEquiv (funExt (ST.elim (λ _ → ST.isSetPathImplicit)
    (ℤ/2-elim (sym (cong ST.∣_∣₂ (f .snd))) (sym gen))))
    (compEquiv (ST.setTruncIdempotent≃ (AbGroupStr.is-set (ℤ/2 .snd)))
      (compEquiv (Bits.binary .fst) (RP.bit q , B.basis q)) .snd)

module Positive (m : ℕ) where
  module Col = P.At RP.X ℤ/2Ring m (B.rep (suc m))
  module E = Col.E
  private
    top : (i : ℕ) → isEquiv (E.up i .fst)
    top zero = C.pointwise (suc m)
    top (suc p) = C.pointwise (E.deg (suc p))
    module D = T.At Col.A Col.B (EM→ΩEM+1∙ {G = ℤ/2}) E.up E.column E.commutes
      (λ p → EM≃ΩEM+1 {G = ℤ/2} p .snd) top

  diagonal : (p : ℕ) → isEquiv (ST.map (Q.lift-map p (E.column p) .fst))
  diagonal = D.diagonal (base (suc m) (E.column 0) (cong ST.∣_∣₂ E.read-unit ∙ B.represents (suc m)))

module Scalar where
  module Col = S.At RP.X ℤ/2Ring
  private
    module D = T.At Col.A M.Mapping (EM→ΩEM+1∙ {G = ℤ/2}) M.delooping Col.column Col.stable
      (λ p → EM≃ΩEM+1 {G = ℤ/2} p .snd) C.pointwise
  diagonal : (p : ℕ) → isEquiv (ST.map (Q.lift-map p (Col.column p) .fst))
  diagonal = D.diagonal (base 0 (Col.column 0) refl)
