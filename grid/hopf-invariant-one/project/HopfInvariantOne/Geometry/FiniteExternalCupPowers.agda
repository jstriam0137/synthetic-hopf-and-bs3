{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupPowers where

-- Propagate an ordinary bounded cohomology basis through every finite
-- power by the actual Künneth map. The empty power is handled in all
-- degrees, including the one extra boundary degree of the join.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; module PlusBis; znots)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isContr→isFinSet; isFinSetBool)
open import Cubical.Data.FinSet.Constructors using (isFinSetΠ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomEquiv)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Geometry.ExternalCupDiagonalGroups as Diag
import HopfInvariantOne.Geometry.FiniteExternalCupBinaryBasis as B
import HopfInvariantOne.Geometry.FiniteExternalCupKunnethGroup as K
open PlusBis

record Columns (Y : Type₀) (d : ℕ) : Type₀ where
  field
    count : ℕ
    left right : F.Fin count → ℕ
    degree : (i : F.Fin count) → left i +' right i ≡ d
    representatives : (i : F.Fin count) → Y → EM ℤ/2 (right i)
  module S = B.At Y d count left right degree representatives using (module In; Normalized; comparison)
  field
    normalized : S.Normalized
    basis : (k : ℕ) (le : k ≤ d) → isEquiv (S.In.synthesis k le)
  module Over = K.At Y ℤ/2Ring d count left right degree representatives
  spectrum = S.comparison normalized basis

module At (Y : Type₀) where
  Power : ℕ → Type₀
  Power s = F.Fin s → Y
  private
    ff : Power 0
    ff ()
    point : (t : ℕ) → coHom t ℤ/2 (Power 0) ≃ ST.∥ EM ℤ/2 t ∥₂
    point t = isoToEquiv (ST.setTruncIso (iso (λ f → f ff) (λ a _ → a) (λ _ → refl)
      (λ f → funExt λ v → cong f (funExt (λ ())))))
  power-step : (s : ℕ) → Iso (Power (suc s)) (Power s × Y)
  Iso.fun (power-step s) f = (λ i → f (F.suc i)) , f F.zero
  Iso.inv (power-step s) (f , a) F.zero = a
  Iso.inv (power-step s) (f , a) (F.suc i) = f i
  Iso.sec (power-step s) _ = refl
  Iso.ret (power-step s) f = funExt λ { F.zero → refl ; (F.suc i) → refl }

  empty-power : (t : ℕ) → isFinSet (coHom t ℤ/2 (Power 0))
  empty-power zero = EquivPresIsFinSet (invEquiv (compEquiv (point 0) (compEquiv
    (ST.setTruncIdempotent≃ (AbGroupStr.is-set (ℤ/2 .snd))) (Bits.binary .fst)))) isFinSetBool
  empty-power (suc t) = EquivPresIsFinSet (invEquiv (point (suc t)))
    (isContr→isFinSet (Diag.At.off-diagonal ℤ/2 0 (suc t) znots))

  module From (D : ℕ) (basis : (d : ℕ) → d ≤ D → Columns Y d) where
    finite : (s d : ℕ) → d ≤ D → isFinSet (coHom d ℤ/2 (Power s))
    finite zero d le = empty-power d
    finite (suc s) d le = EquivPresIsFinSet (compEquiv (C.Over.comparison (Power s) C.spectrum .fst) (coHomEquiv d (power-step s) .fst))
      (isFinSetΠ (F.Fin C.count , isFinSetFinData) (λ i → _ , finite s (C.left i) (≤-trans
        (C.right i , +-comm (C.right i) (C.left i) ∙ sym (+'≡+ (C.left i) (C.right i)) ∙ C.degree i) le)))
      where module C = Columns (basis d le)
