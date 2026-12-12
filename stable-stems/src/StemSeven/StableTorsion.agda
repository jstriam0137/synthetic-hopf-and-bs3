{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.StableTorsion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Stable using (K; bridge; stabilize; comparison-path)
open import StemSeven.Projection using (G; Projection)
open import StemSeven.SixOdd using (module Low; module High)
import StemSeven.TorsionBridge as TT

open TT.Along G K (π'-comm 14 {A = S₊∙ 9}) bridge public using (module Stable; module At)

to-spectrum : (p : ℕ) → GroupEquiv (Low.group p) (High.group p) →
  GroupEquiv (Low.group p) (Stable.group p)
to-spectrum p i = compGroupEquiv i (At.equivalence p)

two : GroupEquiv (ℤGroup/ 16) (High.group 16) → GroupEquiv (ℤGroup/ 16) (Stable.group 16)
two i = compGroupEquiv i (At.equivalence 16)

abstract
  at-one : (h : Projection) (i : GroupEquiv (ℤGroup/ 16) (High.group 16)) →
    fst (fst (fst i) (1 , tt)) ≡ pos 225 ℤ[ G ]· ∣ suspMap 14 h ∣₂ →
    fst (fst (fst (two i)) (1 , tt)) ≡ pos 225 ℤ[ K ]· stabilize h
  at-one h i p = At.computes 16 (fst (fst i) (1 , tt)) ∙ cong (fst (fst bridge)) p
    ∙ homPresℤ· (GroupEquiv→GroupHom bridge) ∣ suspMap 14 h ∣₂ (pos 225)
    ∙ cong (pos 225 ℤ[ K ]·_) (comparison-path h)
