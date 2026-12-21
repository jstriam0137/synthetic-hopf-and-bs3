{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimHigh where

-- The marked Toda projection is nonzero. Its low lift is detected
-- by the top cell of J₂(S⁴) and survives eight more suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import SuspendedClasses using (pointed)
open import RimWalk
open Walk
open import RimTransit using (Compare; module Shift)
open import SuspensionComposition using (S; raise; iterate; module Along)
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import LowProducts using (η; module StableRight)
open import StableStems.Range using (module Stem)
open import UnstableClient using (double-injective)
open import BS3OctonionicProjection using (projection; spherical)
open import StemSeven.JamesDescent using (double)
open import StemSeven.JamesEta using (module W₄)
import StemSeven.Parity as P
import RimLayer as L
open import RimTower using (module Climb; adj-agree; represent)
open import RimWitness using (Witness; exists)

open IsGroupHom

private
  E = iterate 11 4 8
  e₄ = Stem.stabilize 7 4
  abstract
    injective : isInjective E
    injective x p₀ = double-injective x (P.On.mono projection spherical (fst double x) q₀)
      where
      y : fst (Stem.G 7 0)
      y = fst (iterate 11 4 4) x
      q₀ : y ≡ 1π' 16
      q₀ = sym (retEq (fst e₄) y) ∙ cong (invEq (fst e₄)) (p₀ ∙ sym (pres1 (snd e₄)))
        ∙ retEq (fst e₄) (1π' 16)

Front : (S₊∙ 16 →∙ S₊∙ 13) → Type₀
Front a = Σ[ v ∈ Walk {z = north} (fst a) (fst (Along.ordinary 6 6 9 L.d))
    (fst (Along.ordinary 7 6 9 (η 4))) (fst (Along.ordinary 9 6 9 L.r)) (fst (Along.ordinary 9 7 9 L.s)) ] Live v

module At (v : L.Rep) where
    a = fst v
    b = suspMap 6 a
    c = raise 7 4 8 b
    module T₀ = Climb 10 7 8 4 b (suspFun∙ (fst L.d)) (suspFun∙ (fst (η 4)))
      (suspFun∙ (fst L.r)) (suspFun∙ (fst L.s))

    abstract
      high : Witness a → Front c
      high w = apply (subst (λ f → Σ[ z ∈ T₀.Row 0 f ] Live z)
        (adj-agree {Z = S₊∙ 4} 6 a) w)
        where
        apply : (Σ[ z ∈ T₀.Row 0 (fst b) ] Live z) → Front c
        apply (x , live) = T₀.Start.climb x 8 (isConnectedSubtr 12 2 (sphereConnected 13))
          (isConnectedSubtr 3 11 (sphereConnected 13))
          (λ z → live (injective ∣ value x ∣₂ (represent 11 4 8 (value x) ∙ z)))
