{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdmissibleDegreeZeroRank where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSetBool; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1; cardEquiv)
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Connected using (H⁰conn)
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow as Window
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Algebra.AdmissibleBinaryMonomials as Binary
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Full
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)

module At (k : ℕ) where
  n = suc k
  private
    module Low = Window.Low (Words.Strict n) (Window.discrete-strict n)
      (λ v → n + Words.degree (v .fst)) n zero-<suc (λ _ → ≤SumLeft) using (zero-degree-unit)
    Mons = Binary.At.Monomials n 0 zero-<suc
    polynomials : FinSet ℓ-zero
    polynomials = Mons , EquivPresIsFinSet (Binary.At.binary-index n 0 zero-<suc)
      (isFinOrd→isFinSet (Full.At.enumeration n 0 zero-<suc))
  rank : Full.At.rank n 0 zero-<suc ≡ 1
  rank = isContr→card≡1 polynomials ((FCM.ε , refl) , λ { (x , e) → Σ≡Prop (λ _ → isSetℕ _ _) (sym (Low.zero-degree-unit x e)) })
  scalar : coHom 0 ℤ/2 (EM ℤ/2 n) ≃ Bool
  scalar = compEquiv (H⁰conn (isConnectedSubtr' k 2 (isConnectedEM {G' = ℤ/2} n)) ℤ/2 .fst) (binary .fst)
  finite : isFinSet (coHom 0 ℤ/2 (EM ℤ/2 n))
  finite = EquivPresIsFinSet (invEquiv scalar) isFinSetBool
  cardinality : card (_ , finite) ≡ 2 ^ Full.At.rank n 0 zero-<suc
  cardinality = cardEquiv (_ , finite) (Bool , isFinSetBool) PT.∣ scalar ∣₁ ∙ sym (cong (2 ^_) rank)
