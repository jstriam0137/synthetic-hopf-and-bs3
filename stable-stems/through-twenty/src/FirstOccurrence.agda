{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FirstOccurrence where

-- Serre on the first occurrence of odd-primary torsion. For a prime
-- p = 3 + q and each odd n = 3 + 2r the first positive stem with
-- p-torsion is s = 2p−3. Its entire p-primary subgroup is cyclic of
-- order p, and suspension identifies it with the stable subgroup.
-- Its generator is the suspension of the Bockstein-normalized class on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_; snotz)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; ≤-sucℕ)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableStems.Range using (module Stem)
open import PrimaryVanishing using (Free)
open import FirstWordRange using (Units)
open import PrimeUnits public using (Prime)
import PrimeUnits
import PrimaryVanishing
import FirstSuspension
import FirstOccurrenceMarked

-- The stem index here is 1 + t. The sphere dimension is 3 + 2r.
OddGroup : ℕ → ℕ → Group₀
OddGroup t r = π'Gr (suc (r · 2 + (2 + t))) (S₊∙ (suc (r · 2 + 2)))

module With (q : ℕ) (u : Units q) where
  p = 3 + q
  cutoff = 2 + q · 2
  stem = suc cutoff
  C = ℤGroup/ p
  module Base = FirstOccurrenceMarked.At q u
  module First = FirstSuspension.First q u
  module R = First.R

  abstract
    nonzero : {G : Group₀} (e : GroupEquiv C G) →
        ¬ fst (fst e) fone ≡ GroupStr.1g (snd G)
    nonzero e h = snotz (cong fst (sym (retEq (fst e) fone)
        ∙ cong (invEq (fst e)) (h ∙ sym (IsGroupHom.pres1 (snd e)))
        ∙ retEq (fst e) (0 , tt)))

  module Below (t : ℕ) (small : t < cutoff) where
    private
      module A = FirstSuspension.Range q u t (≤-trans ≤-sucℕ small)
      module V = PrimaryVanishing.At p

    abstract
      odd : (r : ℕ) → Free p (OddGroup t r)
      odd r = A.Odd.free r (Base.below t small)

      stable : (k : ℕ) → Free p (Stem.G (suc t) k)
      stable k = A.Stable.free k (Base.below t small)

      odd-power : (r a : ℕ) → Free (p ^ a) (OddGroup t r)
      odd-power r = V.powers {G = OddGroup t r} (odd r)

      stable-power : (k a : ℕ) → Free (p ^ a) (Stem.G (suc t) k)
      stable-power k = V.powers {G = Stem.G (suc t) k} (stable k)

  module Odd (r : ℕ) where
    module A = First.Odd r
    G = OddGroup cutoff r
    open A public using (module Primary; map)
    open A.Given Base.reduced public using (equivalence; marked; reduced; reduce)

    chart : GroupEquiv C Primary.group
    chart = A.Given.chart Base.reduced Base.chart

    generator : fst G
    generator = fst map Base.generator

    at-one : fst (fst (fst chart) fone) ≡ generator
    at-one = refl

    alive : ¬ generator ≡ GroupStr.1g (snd G)
    alive h = nonzero chart (Σ≡Prop (λ _ → GroupStr.is-set (snd G) _ _) h)

  module Stable (k : ℕ) where
    module A = First.Sphere k
    G = R.G k
    open A public using (module Primary; map)
    open A.Given Base.reduced public using (equivalence; marked; reduced; reduce)

    chart : GroupEquiv C Primary.group
    chart = A.Given.chart Base.reduced Base.chart

    generator : fst G
    generator = fst map Base.generator

    at-one : fst (fst (fst chart) fone) ≡ generator
    at-one = refl

    alive : ¬ generator ≡ GroupStr.1g (snd G)
    alive h = nonzero chart (Σ≡Prop (λ _ → GroupStr.is-set (snd G) _ _) h)

  -- Every residue, in particular 1, is preserved by double
  -- suspension on odd spheres and single suspension stably.
  odd-step : (r : ℕ) (x : fst C) →
    fst (First.A.W.D.E² r) (fst (fst (fst (Odd.chart r)) x))
      ≡ fst (fst (fst (Odd.chart (suc r))) x)
  odd-step r x = refl

  stable-step : (k : ℕ) (x : fst C) →
    fst (fst (R.step k)) (fst (fst (fst (Stable.chart k)) x))
      ≡ fst (fst (fst (Stable.chart (suc k))) x)
  stable-step k x = refl

module At (q : ℕ) (prime : Prime (3 + q)) = With q (PrimeUnits.units q prime)
