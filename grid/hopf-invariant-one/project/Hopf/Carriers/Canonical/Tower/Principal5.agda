{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Tower.Principal5 where

-- Generated retained-input successor 4. Its input is entirely
-- combinatorial: lower input, target certificates, and lower input
-- paths over the actual program paths. No cochain filling space is
-- declared proposition-valued. Interpretation retains normalization.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedAssociativity using (strictPrecomposeAsComposition)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id

import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation5 as Original

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module O = Original.Construction Cell proper inclusive weaken rank ident T propT inside X
  open O public using (module S; module E; module P; Selection; drop; lowerPair)
  all : S.Region
  all _ = Unit*
  forget : (V : S.Region) (q : Cell) → V q → all q
  forget _ _ _ = tt*
  cone : Cell → S.Region
  cone p q = inclusive q p
  universal : (p : Cell) → S.Certificate (cone p) p
  universal p q h = h

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module Q = O.Solid solid
    module CC = Cochains.Construction Cell proper inclusive weaken rank
    open Q public hiding (readback; readerComparison)
    module Run (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inc : (p : Cell) → U p → V p) (faces : Selection U)
      (w : Q.Input U V pair inc faces) where
      module Full = Q.Reading U V pair inc faces w
      module AtCone (p : Cell) (u : S.Certificate U p) where
        localPair = P.restrictTotal5 {U = cone p} {V = U} {W = V} u pair
        localWitness = Q.restrictInput {U = cone p} {V = U} {W = V} u pair inc faces w
        module ConeRun = Q.Reading (cone p) V localPair
          (λ q h → inc q (u q h)) (λ q h → faces q (u q h)) localWitness
        module AtRank (r : rank p ≡ 4) = ConeRun.At p r (universal p)

      result : Q.reader U V pair faces ≡ Q.restriction U V inc
      result i =
        (λ s → S.cochain5 (fst (Full.lowerReadback i) s)
          (λ p r u → fst (AtCone.AtRank.operatorComparison p u r i) s)) ,
        (λ x h → S.cochain5 (snd (Full.lowerReadback i) x h)
          (λ p r u → snd (AtCone.AtRank.operatorComparison p u r i) x h))

    open Run public renaming (result to readback)
    readerComparison : (m : C.Model5) (U V : S.Region) (pair : P.TotalProgram5 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      composeNormalized (S.const9 V {X = X}) (E.constEnv5 U) (S.const5 U {X = X})
        (E.makePair5 U V pair) (C.readEnvPair5 m U) ≡ restriction U V inclusion
    readerComparison m U V pair inclusion faces witness =
      sym (strictPrecomposeAsComposition (S.const9 V {X = X}) (E.makeEnv5 U V pair)
        (S.const5 U {X = X}) (C.readEnvPair5 m U))
      ∙ cong (strictPrecomposeNormalized (S.const9 V {X = X}) (E.makeEnv5 U V pair)
          (S.const5 U {X = X})) (comparison m U faces)
      ∙ readback U V pair inclusion faces witness
