{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.MappingPages where

-- All actual positive-representative Serre pages, their differentials,
-- ordinary next-page homology, and proved quadrant vanishing. These
-- retain coefficient precision rather than silently identifying it.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc; ≤-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import HopfInvariantOne.Geometry.HomotopyLES
import HopfInvariantOne.Serre.MappingTower as Mapping
import HopfInvariantOne.Serre.MappingStableExactCouple as Initial
import HopfInvariantOne.Serre.IteratedStableExactCouple as Iterated
import HopfInvariantOne.Serre.DerivedStableExactCouple as Derived
import HopfInvariantOne.Serre.HomologyEquivalence as Homology
import HopfInvariantOne.Serre.HomotopyVanishing as Vanishing
import HopfInvariantOne.Serre.LayerCoefficients as Coefficients
open import HopfInvariantOne.Serre.SectionProjectionRange using (hlevel-monotone)

module Construction {ℓB ℓF ℓG : Level} (B : Type ℓB)
  (F : B → Type ℓF) (G : AbGroup ℓG) where
  module S = Initial.Construction B F G
  module I = Iterated.Construction S.actual-couple
  open I public using (page; module Page; differential; differential-squared-zero; complex;
    next-homology-equivalence)
  module Tower (N : ℕ) = Mapping.Construction B F G N
  module D (r : ℕ) = Derived.Construction (page r)

  stage-past-terminal : (N q : ℕ) → suc N ≤ q → isContr (typ (Tower.Stage N q))
  stage-past-terminal N q bound = Tower.Tower.stage-contractible N q
    (λ b → hlevel-monotone (2 + N) (suc q) (suc-≤-suc bound)
      (isOfHLevelΠ (2 + N) (λ _ → hLevelEM G N)))

  layer-past-terminal : (N q : ℕ) → suc N ≤ q → isContr (typ (Tower.Layer N q))
  layer-past-terminal N q bound = isContrΣ (stage-past-terminal N (suc q) (≤-suc bound))
    (λ _ → isContr→isContrPath (stage-past-terminal N q bound) _ _)

  initial-negative-column : (N q t : ℕ) → q ≤ 2 + t
    → isContr (Page.Layer 0 N q t .fst)
  initial-negative-column N q t bound =
    Vanishing.truncated-homotopy-contractible (Tower.Layer N q) (2 + t)
      (hlevel-monotone (suc q) (3 + t) (suc-≤-suc bound) (Tower.layer-truncated N q))

  initial-negative-row : (N q t : ℕ) → suc N ≤ q
    → isContr (Page.Layer 0 N q t .fst)
  initial-negative-row N q t bound =
    Vanishing.truncated-homotopy-contractible (Tower.Layer N q) (2 + t)
      (isContr→isOfHLevel (3 + t) (layer-past-terminal N q bound))

  negative-column : (r N q t : ℕ) → q ≤ 2 + t
    → isContr (Page.Layer r N q t .fst)
  negative-column zero = initial-negative-column
  negative-column (suc r) N q t bound = isOfHLevelRespectEquiv 0 (D.actual-quotient r N q t .fst)
    (Homology.middle-contractible (D.T.complex r N q t)
      (negative-column r (suc N) (suc q) (suc t) (suc-≤-suc bound)))

  negative-row : (r N q t : ℕ) → suc N ≤ q
    → isContr (Page.Layer r N q t .fst)
  negative-row zero = initial-negative-row
  negative-row (suc r) N q t bound = isOfHLevelRespectEquiv 0 (D.actual-quotient r N q t .fst)
    (Homology.middle-contractible (D.T.complex r N q t)
      (negative-row r (suc N) (suc q) (suc t) (suc-≤-suc bound)))

module InitialCoefficients {ℓB ℓF ℓG : Level} (B : Pointed ℓB)
  (simply-connected : isConnected 3 (typ B)) (F : typ B → Type ℓF) (G : AbGroup ℓG) where
  module P = Construction (typ B) F G
  module L (p b t : ℕ) = Coefficients.Construction B simply-connected F G (suc (t + p)) b

  Entry : (p b t : ℕ) → AbGroup (ℓ-max ℓB (ℓ-max ℓF ℓG))
  Entry p b t = P.Page.Layer 0 ((3 + (t + p)) + b) (3 + (t + p)) t

  coefficient-equivalence : (p b t : ℕ)
    → AbGroupEquiv (Entry p b t) (coHomGr p (coHomGr b G (F (pt B))) (typ B))
  coefficient-equivalence p b t = L.homotopy-cohomology-group-equivalence p b t (suc t) p refl
