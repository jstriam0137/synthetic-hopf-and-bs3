{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyBinary where

-- The quotient bound counts the full 2-primary subgroup now
-- that the representable group is known to be finite.

open import Cubical.Foundations.Prelude
open import StemThree.FiniteFamilyBound using (Bound)

private module FiniteTowerReduction where
  -- An involution in a finite abelian group cannot have arbitrarily
  -- deep dyadic roots. A bound on finite families suffices.
  open import Cubical.Foundations.Equiv using (invEq; retEq; compEquiv)
  open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
  open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-trans; zero-≤; ≤-+ʳ; suc-≤-suc)
  open import Cubical.Data.Fin.Base using (inject<; toℕ-injective)
  open import Cubical.Data.FinSet.Base using (isFinSet)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.AbGroup.Base
  open import DyadicPowers using (size; module At)
  open import TowerPrimary using (Reduced)
  import DyadicBound

  private
    grows : (n : ℕ) → n < size n
    grows zero = ≤-refl
    grows (suc n) = ≤-trans (suc-≤-suc (grows n))
      (≤-+ʳ {k = size n} (≤-trans (suc-≤-suc zero-≤) (grows n)))

    room : {X : Type₀} (f : isFinSet X) → Bound (size (fst f)) X
    room (n , es) r g = T.map (λ u → let e = compEquiv u (SumFin≃Fin n) in
      (λ i → inject< (grows n) (fst e (g i))) ,
      (λ i j p → sym (retEq e (g i)) ∙ cong (invEq e)
        (toℕ-injective {k = n} (cong fst p)) ∙ retEq e (g j))) es

  module For (V : AbGroup ℓ-zero) where
    private module A = AbGroupStr (snd V)
    open At V using (D)
    abstract
      reduced : (r : ℕ) → Bound (size r) (fst V) → Reduced (AbGroup→Group V)
      reduced r b x h roots = T.rec (A.is-set _ _) (λ { (v , t) → sym t
         ∙ DyadicBound.For.drop V r b v (cong (D 1) t ∙ h) }) (roots r)

      finite : isFinSet (fst V) → Reduced (AbGroup→Group V)
      finite f = reduced (fst f) (room f)

open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base)
open import DyadicPowers using (module Op; dyadic)
open import ReadPrimary using (Primary)
open import StableInduction using (V)
open import TowerPrimary using (Reduced; transport-reduced)
open import HigherBinary using (module Stem20)
import PositiveStableFiniteness as Finite

abstract
  reduced : (s k : ℕ) → Reduced (Stem.G (suc s) k)
  reduced s k = transport-reduced (invGroupEquiv (Stem.stabilize (suc s) k))
    (FiniteTowerReduction.For.finite (V (suc s)) (Finite.At.finite s 0))

open Stem20.A public using (K; L)
open Stem20.A.Complete (reduced 19 24) public
module Section (k : ℕ) = Along (from-base 20 k)

abstract
  eight : (x : fst K) → dyadic K 3 x ≡ Op.1g K
  eight = exponent

  upper : (k : ℕ) → Bound 8 (Σ[ x ∈ fst (Stem.G 20 k) ] Primary (Stem.G 20 k) x)
  upper = Sphere.primary-bound

  section : (k : ℕ) → Bound 8 (Σ[ x ∈ fst (G 20 k) ] Primary (G 20 k) x)
  section = Section.primary-bound
