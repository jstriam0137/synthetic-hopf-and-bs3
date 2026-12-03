{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleAllDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-reflexive; ≤-sucℕ; ≤-trans; ≤SumRight; pred-≤-pred; zero-<suc)
open import Cubical.Data.FinSet.Base using (card; isFinSet; isPropIsFinSet)
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Prior
import HopfInvariantOne.Geometry.AdmissibleDegreeZeroRank as Zero
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as Finite
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Model

import HopfInvariantOne.Geometry.EMAdmissibleRankStep as Rank

module From (k D : ℕ) (prior : Prior.At.Previous k D) where
  private
    same-card : {A : Type₀} (a b : isFinSet A) → card (A , a) ≡ card (A , b)
    same-card a b = cong fst (isPropIsFinSet a b)
  bound : (d : ℕ) → d ≤ suc D → card (_ , Finite.single (suc k) d) ≤ 2 ^ Model.At.rank (2 + k) d zero-<suc
  bound zero inside = ≤-reflexive (same-card (Finite.single (suc k) 0) (Zero.At.finite (suc k)) ∙ Zero.At.cardinality (suc k))
  bound (suc n) inside = Rank.At.upper k D n inside prior

