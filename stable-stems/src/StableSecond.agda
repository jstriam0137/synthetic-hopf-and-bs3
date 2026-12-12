{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StableSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedEtaChain using (η₃; η₄)
open import MetastableEtaClassification using (η₄η₅)
open import EtaSquareGroup using (five-three; five-three-at-one)
open import SecondSuspension using (critical-suspension; stable-suspension)

-- k = 0 is π₆(S⁴); the forward maps in both comparisons are suspension.
second-stem : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (π'Gr (5 + k) (S₊∙ (4 + k)))
second-stem zero = compGroupEquiv {F = ℤGroup/ 2} {G = π'Gr 4 (S₊∙ 3)} {H = π'Gr 5 (S₊∙ 4)} five-three critical-suspension
second-stem (suc k) = compGroupEquiv {F = ℤGroup/ 2} {G = π'Gr (5 + k) (S₊∙ (4 + k))} {H = π'Gr (6 + k) (S₊∙ (5 + k))} (second-stem k) (stable-suspension k)

eta-square-map : (k : ℕ) → S₊∙ (6 + k) →∙ S₊∙ (4 + k)
eta-square-map zero = η₄η₅
eta-square-map (suc k) = suspMap {A = S₊∙ (4 + k)} (5 + k) (eta-square-map k)

second-stem-at-one : (k : ℕ) →
  fst (fst (second-stem k)) (1 , tt) ≡ ST.∣ eta-square-map k ∣₂
second-stem-at-one zero = cong (fst (fst critical-suspension)) five-three-at-one
  ∙ cong ST.∣_∣₂ (suspend-composite-at 3 4 η₃ η₄)
second-stem-at-one (suc k) =
  cong (fst (fst (stable-suspension k))) (second-stem-at-one k)
