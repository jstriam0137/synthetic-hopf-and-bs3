{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Explicit.CanonicalEvaluation4 where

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
import Hopf.Foundations.NormalizedCellOperators as Operators
import Hopf.Foundations.NormalizedHomotopyCorner as Corner
import Hopf.Foundations.NormalizedOperatorSquare as Square
import Hopf.Cochains.CanonicalExtensionData4 as Environment
import Hopf.Cochains.CanonicalEvaluation3 as Previous
import Hopf.Cochains.CanonicalEvaluationIdentity3 as PreviousIdentity
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductivePathEndpointCast as Endpoint
import Hopf.Carriers.Induction.CarrierRestrictionData4 as Programs

import Hopf.Cochains.CanonicalEvaluation4 as Original
import Hopf.Carriers.Canonical.Values.MapValue4 as Value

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
    module M = Value.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module CC = Cochains.Construction Cell proper inclusive weaken rank
    open Q public hiding (readback; readerComparison)
    module Run (U V : S.Region) (pair : P.TotalProgram4 U V)
      (inc : (p : Cell) → U p → V p) (faces : Selection U)
      (w : Q.Input U V pair inc faces) where
      module Full = Q.Reading U V pair inc faces w
      module AtCone (p : Cell) (u : S.Certificate U p) where
        localPair = P.restrictTotal4 {U = cone p} {V = U} {W = V} u pair
        localWitness = Q.restrictInput {U = cone p} {V = U} {W = V} u pair inc faces w
        module ConeRun = Q.Reading (cone p) V localPair
          (λ q h → inc q (u q h)) (λ q h → faces q (u q h)) localWitness
        module AtRank (r : rank p ≡ 3) = ConeRun.At p r (universal p)
        terminalPair = P.mapTotal4 {U = cone p} {V = V} {W = all} (forget V) localPair
        terminalWitness = Q.mapInput {U = cone p} {V = V} {W = all} (forget V) localPair
          (λ q h → inc q (u q h)) (λ q h → faces q (u q h)) localWitness
        module TerminalRun = Q.Reading (cone p) all terminalPair
          (forget (cone p)) (λ q h → faces q (u q h)) terminalWitness
        module TerminalRank (r : rank p ≡ 3) = TerminalRun.At p r (universal p)


        original = Q.readback (cone p) V localPair
          (λ q h → inc q (u q h)) (λ q h → faces q (u q h)) localWitness
        atTerminal = Q.readback (cone p) all terminalPair
          (forget (cone p)) (λ q h → faces q (u q h)) terminalWitness
        sameValue : (i : I) (x : X) → Id.Identity {A = S.Cochain4 (cone p) X}
          (fst (original i) (S.const9 V x)) (fst (atTerminal i) (S.const9 all x))
        sameValue i x = M.mapValue {U = cone p} {V = V} {W = all} (forget V) localPair
          (λ q h → inc q (u q h)) (λ q h → faces q (u q h)) localWitness i (S.const9 all x)
        localHistory : (i : I) (x : X) →
          S.const4 (cone p) x ≡ fst (original i) (S.const9 V x)
        localHistory i x = Id.castPath {A = S.Cochain4 (cone p) X} Id.identity
          (Id.reverse (sameValue i x)) (snd (atTerminal i) x)

        actualBound : (i : I) (x : X) (h : I) → S.Cochain3 (S.Below p) X
        actualBound i x h = S.res3 {U = S.Below p} {V = U} (S.includeFaces u) {X = X}
          (snd (Full.lowerReadback i) x h)
        cellBound : (i : I) (x : X) (h : I) → S.Cochain3 (S.Below p) X
        cellBound i x h = S.res3 {U = S.Below p} {V = cone p} (S.includeFaces (universal p)) {X = X}
          (CC.lower4 (localHistory i x h))
        boundaryIdentity : (i : I) (x : X) (h : I) →
          Id.Identity {A = S.Cochain3 (S.Below p) X} (cellBound i x h) (actualBound i x h)
        boundaryIdentity i x h = Id.identity {A = S.Cochain3 (S.Below p) X} {x = actualBound i x h}
        cellHistory : (r : rank p ≡ 3) (i : I) (x : X) (h : I) →
          Σ X (λ y → actualBound i x h ≡ S.const3 (S.Below p) y)
        cellHistory r i x h = fst c , Id.castPath (boundaryIdentity i x h) Id.identity (snd c)
          where c = S.layer4 (localHistory i x h) p r (universal p)

      result : Q.reader U V pair faces ≡ Q.restriction U V inc
      result i =
        (λ s → S.cochain4 (fst (Full.lowerReadback i) s)
          (λ p r u → fst (AtCone.AtRank.operatorComparison p u r i) s)) ,
        (λ x h → S.cochain4 (snd (Full.lowerReadback i) x h)
          (λ p r u → AtCone.cellHistory p u r i x h))

    open Run public renaming (result to readback)
    readerComparison : (m : C.Model4) (U V : S.Region) (pair : P.TotalProgram4 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      composeNormalized (S.const9 V {X = X}) (E.constEnv4 U) (S.const4 U {X = X})
        (E.makePair4 U V pair) (C.readEnvPair4 m U) ≡ restriction U V inclusion
    readerComparison m U V pair inclusion faces witness =
      sym (strictPrecomposeAsComposition (S.const9 V {X = X}) (E.makeEnv4 U V pair)
        (S.const4 U {X = X}) (C.readEnvPair4 m U))
      ∙ cong (strictPrecomposeNormalized (S.const9 V {X = X}) (E.makeEnv4 U V pair)
          (S.const4 U {X = X})) (comparison m U faces)
      ∙ readback U V pair inclusion faces witness
