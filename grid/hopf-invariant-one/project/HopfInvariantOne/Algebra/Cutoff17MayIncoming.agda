{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17MayIncoming where

-- The two actual incoming boundaries at May weight seven are linearly
-- independent, as witnessed by the identity minor of endpoint probes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Maybe.Base using (just)
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.MayEndpointProbeReads as Read
import HopfInvariantOne.Algebra.MayEndpointBoundaryProbes as Row
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as Diff
import HopfInvariantOne.Algebra.WangMiddleFiniteCuts as F
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.EndpointCutRestriction as E

module At (d : ℕ) (degree : d ≡ Family.At.d 0) where
  private
    module O = Ordered.Construction d 7 1
    U V : W.Word 2
    U = (1 , 0) , (2 , 1) , tt
    V = (3 , 0) , (0 , 1) , tt
    module LU = Lift.Construction d 8 2 U (sym degree) refl
    module LV = Lift.Construction d 8 2 V (sym degree) refl
  source-left = O.class LU.checked
  source-right = O.class LV.checked
  differential = Diff.InDegree.d₁ d 7 1
  read-left = Read.Construction.read d 6 2 just F.probe-B
  read-right = Read.Construction.read d 6 2 just F.probe-C
  private
    on-U : (q : P.Four) → Read.Construction.read d 6 2 just q .fst (differential .fst source-left)
      ≡ P.parity (P.Pullback.apply just q) (E.cuts (X.extract 2 U))
    on-U q = Row.Construction.on-column d 6 1 just q LU.checked
      ∙ cong (λ v → P.parity (P.Pullback.apply just q) (E.cuts (X.extract 2 v))) LU.expanded
    on-V : (q : P.Four) → Read.Construction.read d 6 2 just q .fst (differential .fst source-right)
      ≡ P.parity (P.Pullback.apply just q) (E.cuts (X.extract 2 V))
    on-V q = Row.Construction.on-column d 6 1 just q LV.checked
      ∙ cong (λ v → P.parity (P.Pullback.apply just q) (E.cuts (X.extract 2 v))) LV.expanded
  left-left : read-left .fst (differential .fst source-left) ≡ true
  left-left = on-U F.probe-B
  left-right : read-left .fst (differential .fst source-right) ≡ false
  left-right = on-V F.probe-B
  right-left : read-right .fst (differential .fst source-left) ≡ false
  right-left = on-U F.probe-C
  right-right : read-right .fst (differential .fst source-right) ≡ true
  right-right = on-V F.probe-C
