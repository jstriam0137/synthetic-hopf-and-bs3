{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Tower.Principal6 where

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

import Hopf.Carriers.Canonical.Tower.Raw6 as Original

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
    open Q public hiding (readback)
    module Run (U V : S.Region) (pair : P.TotalProgram6 U V)
      (inc : (p : Cell) → U p → V p) (faces : Selection U)
      (w : Q.Input U V pair inc faces) where
      module Full = Q.Reading U V pair inc faces w
      module AtCone (p : Cell) (u : S.Certificate U p) where
        localPair = P.restrictTotal6 {U = cone p} {V = U} {W = V} u pair
        localWitness = Q.restrictInput {U = cone p} {V = U} {W = V} u pair inc faces w
        module ConeRun = Q.Reading (cone p) V localPair
          (λ q h → inc q (u q h)) (λ q h → faces q (u q h)) localWitness
        module AtRank (r : rank p ≡ 5) = ConeRun.At p r (universal p)


        matched : Id.Identity
          (Q.Lower.readback (cone p) V (lowerPair localPair) (λ q h → inc q (u q h))
            (λ q h → faces q (u q h)) (Q.lowerInput localWitness))
          (cong (postcomposeNormalized (S.const9 V {X = X}) (S.const5 U {X = X})
            (S.res5 u {X = X})) Full.lowerReadback)
        matched = Q.Natural.sourceIdentity {U = cone p} {V = U} {W = V} u (lowerPair pair) inc faces (Q.lowerInput w)
        module At (r : rank p ≡ 5) (i : I) where
          localRead = ConeRun.result i
          lowerV : (s : S.Cochain9 V X) → Id.Identity {A = S.Cochain5 (S.Below p) X}
            (S.res5 {U = S.Below p} {V = cone p} (S.includeFaces (universal p)) {X = X}
               (CC.lower6 (fst localRead s)))
            (S.res5 {U = S.Below p} {V = U} (S.includeFaces u) {X = X}
               (fst (Full.lowerReadback i) s))
          lowerV s = Id.apply (λ t → S.res5 {U = S.Below p} {V = cone p} (S.includeFaces (universal p)) {X = X}
            (fst (t i) s)) matched
          lowerN : (x : X) (h : I) → Id.Identity {A = S.Cochain5 (S.Below p) X}
            (S.res5 {U = S.Below p} {V = cone p} (S.includeFaces (universal p)) {X = X}
               (CC.lower6 (snd localRead x h)))
            (S.res5 {U = S.Below p} {V = U} (S.includeFaces u) {X = X}
               (snd (Full.lowerReadback i) x h))
          lowerN x h = Id.apply (λ t → S.res5 {U = S.Below p} {V = cone p} (S.includeFaces (universal p)) {X = X}
            (snd (t i) x h)) matched
          value : (s : S.Cochain9 V X) → Σ X (λ y →
            S.res5 {U = S.Below p} {V = U} (S.includeFaces u) {X = X} (fst (Full.lowerReadback i) s) ≡ S.const5 (S.Below p) y)
          value s = fst c , Id.castPath (lowerV s) Id.identity (snd c)
            where c = S.layer6 (fst localRead s) p r (universal p)
          normal : (x : X) (h : I) → Σ X (λ y →
            S.res5 {U = S.Below p} {V = U} (S.includeFaces u) {X = X} (snd (Full.lowerReadback i) x h) ≡ S.const5 (S.Below p) y)
          normal x h = fst c , Id.castPath (lowerN x h) Id.identity (snd c)
            where c = S.layer6 (snd localRead x h) p r (universal p)

      result : Q.reader U V pair faces ≡ Q.restriction U V inc
      result i =
        (λ s → S.cochain6 (fst (Full.lowerReadback i) s)
          (λ p r u → AtCone.At.value p u r i s)) ,
        (λ x h → S.cochain6 (snd (Full.lowerReadback i) x h)
          (λ p r u → AtCone.At.normal p u r i x h))

    open Run public renaming (result to readback)
