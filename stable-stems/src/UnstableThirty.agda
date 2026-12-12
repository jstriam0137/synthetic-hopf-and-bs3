{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableThirty where

-- The two successive James descents halve the seventh-sphere
-- coordinate twice. The second injective suspension also reduces
-- the double-image bound to a bound on the first suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound)
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as J
import UnstableSixty as Sixty

abstract
  image : isInjective B.Six.suspension → ImageBound 30 (fst J.double) →
    ImageBound 30 (fst B.Five.suspension)
  image inj small n f = T.map (λ { (lab , p) → lab , λ i j r →
    isInjective→isMono B.Six.suspension inj (p i j r) }) (small n f)

module _ (six : isInjective B.Six.suspension) (five : isInjective B.Five.suspension)
    (small : ImageBound 30 (fst J.double))
    (chart : GroupEquiv (ℤGroup/ 60) (π'Gr 12 (S₊∙ 6))) where
  private module U = Sixty.Halve 28 B.Five.suspension five (image six small) chart J.ToSix.twice

  abstract
    thirty : GroupEquiv (ℤGroup/ 30) (π'Gr 11 (S₊∙ 5))
    thirty = U.equivalence

    suspension-one : fst B.Five.suspension (fst (fst thirty) (1 , tt)) ≡
      pos 2 ℤ[ π'Gr 12 (S₊∙ 6) ]· fst (fst chart) (1 , tt)
    suspension-one = U.suspension-one
