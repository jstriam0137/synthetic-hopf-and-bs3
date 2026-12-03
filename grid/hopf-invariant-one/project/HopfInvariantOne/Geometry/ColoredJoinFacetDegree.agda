{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinFacetDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.Fin.Base using (fone; fzero≠fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (Susp; Bool≃Susp⊥; S¹≃SuspBool)
open import Cubical.HITs.Susp.Properties using (congSuspEquiv)
open import Cubical.HITs.Pushout.Base using (cofib; PushoutSusp≃Susp)
open import Cubical.HITs.Pushout.Properties using (pushoutEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomFun; coHomEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)
open import HopfInvariantOne.Serre.NonzeroPagePassage using (Nonzero; nonzero-unique; image-nonzero)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (boundary; into; pair)
open import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation using (module One; disk-contract; erase; Target; orientation)

private
  sphere-step : (s : ℕ) → Susp (S₊ s) ≃ S₊ (suc s)
  sphere-step zero = invEquiv S¹≃SuspBool
  sphere-step (suc s) = idEquiv _
  B : ℕ → Type₀
  B = λ s → boundary (pair s)
  quotient-susp : (s : ℕ) → One.Q s ≃ Susp (B s)
  quotient-susp s = compEquiv (pushoutEquiv (λ _ → tt) (into (pair s)) (λ _ → tt) (λ _ → tt)
    (idEquiv (B s)) (idEquiv Unit) (erase (disk-contract s)) refl refl) (PushoutSusp≃Susp {A = B s})

domain-sphere : (s : ℕ) → B (suc s) ≃ S₊ s
domain-sphere zero = compEquiv (One.side 0) (invEquiv Bool≃Susp⊥)
domain-sphere (suc s) = compEquiv (One.side (suc s)) (compEquiv (congSuspEquiv (domain-sphere s)) (sphere-step s))

quotient-sphere : (s : ℕ) → One.Q s ≃ S₊ s
quotient-sphere zero = compEquiv (quotient-susp 0) (invEquiv Bool≃Susp⊥)
quotient-sphere (suc s) = compEquiv (quotient-susp (suc s)) (compEquiv (congSuspEquiv (domain-sphere s)) (sphere-step s))

-- These charts use only the disk contractions and the sphere model.
-- In particular the target generator is fixed before pulling it back.
target-sphere : (s : ℕ) (i : F.Fin (suc (suc s))) → Target s i ≃ S₊ s
target-sphere s F.zero = quotient-sphere s
target-sphere zero (F.suc F.zero) = invEquiv Bool≃Susp⊥
target-sphere (suc s) (F.suc i) = compEquiv (congSuspEquiv (target-sphere s i)) (sphere-step s)

module Positive (n : ℕ) (i : F.Fin (suc (suc (suc n)))) where
  d = suc n
  line : ∀ {X : Type₀} → X ≃ S₊ d → AbGroupEquiv (coHomGr d ℤ/2 X) ℤ/2
  line e = compGroupEquiv (invGroupEquiv (coHomEquiv d (equivToIso e))) (Hⁿ[Sⁿ,G]≅G ℤ/2 n)
  D = coHomGr d ℤ/2 (B (suc d))
  T = coHomGr d ℤ/2 (Target d i)
  domain-line : AbGroupEquiv D ℤ/2
  domain-line = line (domain-sphere d)
  target-line : AbGroupEquiv T ℤ/2
  target-line = line (target-sphere d i)
  pull = coHomEquiv {G = ℤ/2} d (equivToIso (orientation d i))
  origin = invEq (target-line .fst) fone
  private
    nz : Nonzero ℤ/2 fone
    nz p = fzero≠fone (sym p)
    initial : Nonzero T origin
    initial = image-nonzero {A = ℤ/2} {B = T} (invGroupEquiv target-line) fone nz
    output : Nonzero ℤ/2 (domain-line .fst .fst (pull .fst .fst origin))
    output = image-nonzero {A = D} {B = ℤ/2} domain-line (pull .fst .fst origin) (image-nonzero {A = T} {B = D} pull origin initial)
  degree-one : domain-line .fst .fst (coHomFun {G = ℤ/2} d (orientation d i .fst) origin) ≡ fone
  degree-one = nonzero-unique {A = ℤ/2} idGroupEquiv _ fone output nz
