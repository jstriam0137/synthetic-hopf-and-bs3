{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsStage where

-- An Adams stage is specified by its finite family of observations.
-- The realization condition only compares the kernels in positive
-- internal degrees. Degree zero is handled by the augmentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; _and_; Bool→Type×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage; Observations)
open import FiniteApproximations using (FiniteType)
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsContraction using (module Maps)
open import AdamsTerms using (H)
open import FreeSteenrodLayer using (module Layer)

Window : ℕ → ℕ → Type
Window b D = 3 + (b + D) ≤ suc b + suc b

sub : {b D : ℕ} → Window b D → (u : ℕ) → u ≤ D → Window b u
sub p u h = ≤-trans (suc-≤-suc (suc-≤-suc (suc-≤-suc (≤-+ˡ h)))) p

module Tests (P : Profile) (D : ℕ) where
  degrees : Bool
  degrees = underBound (count P) λ i → (0 <ᵇ shift P i) and (shift P i <ᵇ suc D)

  private
    both : True degrees → (i : ℕ) → i < count P → (0 < shift P i) × (shift P i ≤ D)
    both p i h = <ᵗ→< (fst q) , pred-≤-pred (<ᵗ→< (snd q))
      where
      part = λ (j : ℕ) → (0 <ᵇ shift P j) and (shift P j <ᵇ suc D)
      q = Bool→Type× (0 <ᵇ shift P i) (shift P i <ᵇ suc D) (entries (count P) part p i h)

  low : True degrees → (i : ℕ) → i < count P → 0 < shift P i
  low p i h = fst (both p i h)

  high : True degrees → (i : ℕ) → i < count P → shift P i ≤ D
  high p i h = snd (both p i h)

Spots : Profile → ℕ → Pointed₀ → Type
Spots P b X = Observations X (Layer.coordinates P b)

module State (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module S = Stage {X = X} {L = Layer.coordinates P b} o
  module E = Layer P b
  read : (u : ℕ) → AbGroupHom (H E.L (suc b + u)) (H X (suc b + u))
  read u = coHomHom∙ _ S.q

  Ready : ℕ → Type₁
  Ready D = isConnected (2 + b) (typ X) × FiniteType (typ X)
    × ((u : ℕ) → u ≤ D → isSurjective (read u)) × isInjective (read 0)

  module From (A : Profile) (d : Rows) where
    module Prev = Layer A (suc b) using (L; strand)
    Arrow : (u : ℕ) → Type
    Arrow u = AbGroupHom (H E.L (suc b + u)) (H Prev.L (2 + (b + u)))

    Realized : (u : ℕ) → Arrow u → Type
    Realized u g = Maps.Realizes (E.strand u) (Prev.strand u) d g

    Compared : (u : ℕ) → Arrow u → Type
    Compared u g = Realized u g × ((z : fst (H E.L (suc b + u))) →
      (isInKer (read u) z → isInKer g z) × (isInKer g z → isInKer (read u) z))

    Presented : ℕ → Type₀
    Presented D = (u : ℕ) → 0 < u → u ≤ D → Σ[ g ∈ Arrow u ] Compared u g
