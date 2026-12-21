{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSign where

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
open import StemSeven.JamesEta using (module W₄)


private
  Z = S₊∙ 13
  G = π'Gr 19 Z
  H = π'Gr 15 Z
  module A = GroupStr (snd G)
  module B = GroupStr (snd H)

open IsGroupHom
ρ = -Π (idfun∙ (S₊∙ 13))
abstract
  mirror : (a : S₊∙ 16 →∙ Z) → ∣ ρ ∘∙ a ∣₂ ≡ B.inv ∣ a ∣₂
  mirror a = presinv (snd (StableRight.precompose 3 8 a Z)) ∣ idfun∙ Z ∣₂
    ∙ cong B.inv (cong ∣_∣₂ (∘∙-idʳ a))

  reflects : (v : S₊∙ 20 →∙ Z) → ∣ ρ ∘∙ v ∣₂ ≡ 1π' 20 → ∣ v ∣₂ ≡ 1π' 20
  reflects v z = sym (GroupTheory.invInv G ∣ v ∣₂)
    ∙ cong A.inv (sym (presinv (snd (StableRight.precompose 7 4 v Z)) ∣ idfun∙ Z ∣₂
      ∙ cong A.inv (cong ∣_∣₂ (∘∙-idʳ v))) ∙ z) ∙ GroupTheory.inv1g G

module _ {f : S₊ 16 → S₊ 13} {d : S₊ 16 → S₊ 16} {h : S₊ 17 → S₊ 16}
  {r : S₊ 19 → S₊ 16} {s : S₊ 19 → S₊ 17}
  (w : Walk {z = north} f d h r s) where
  abstract
    change : Live w → Live (post (fst ρ) w)
    change live z = live (reflects (value w)
      (pointed (isConnectedSubtr 3 11 (sphereConnected 13)) (ρ ∘∙ value w)
        (value (post (fst ρ) w)) (natural (fst ρ) w) ∙ z))
