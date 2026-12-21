{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimWitness where

-- The James-stage witness transposes to a live sphere square
-- on S⁵, with actual first letter E y.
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
open import SuspendedClasses using (pointed)
open import LowProducts using (η; ν)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Pushout as P
import StemSeven.JamesReading as J₂
open import StemSeven.JamesLiftable using (read-zero→collapse-zero)
open import StemSeven.JamesEta using (module W₄)
open import RimLayer
open import RimWalk
open import RimRise
open import RimDetection using (module Proof)
open import TriangularCollapse using (from-set)
import ChangCorrection as Rim
open Walk

open import Cubical.Data.Nat using (+-comm)
private
  module Reader = J₂.J₂.LoopComparison 4 (sphereConnected 4) (isConnectedSubtr 2 3 (subst (λ k → isConnected k (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

  abstract
    bottom : (x : S₊ 4) → fst J₂.read-word (P.inr x) ≡ toSusp (S₊∙ 4) x
    bottom = Reader.bottom-is-suspension-unit

    test : (x : S₊∙ 11 →∙ J₂.stage) →
      ¬ (∣ J₂.collapse ∘∙ x ∣₂ ≡ 1π' 11) → ¬ (∣ J₂.read-word ∘∙ x ∣₂ ≡ 1π' 11)
    test x live z = live (read-zero→collapse-zero ∣ x ∣₂ z)

Witness : (a : S₊∙ 7 →∙ S₊∙ 4) → Type₀
Witness a = Σ[ v ∈ Walk {z = north} (adj (toSusp (S₊∙ 4) ∘ fst a))
  (suspFun (fst d)) (suspFun (fst (η 4))) (suspFun (fst r)) (suspFun (fst s)) ] Live v

module For (v : Rep) where
  open At v

  abstract
    realize : (L : a ∘∙ d ≡ const∙ _ _) (R : d ∘∙ r ≡ u) (Q : a ∘∙ η 4 ≡ W₄.w ∘∙ η 4) →
      Witness a
    realize L R Q = rise {X = S₊ 10} {C = S₊ 7} {B = S₊ 8}
      {Z = J₂.stage} {Y = S₊∙ 5} {f = P.inr ∘ fst a} {d = fst d} {h = fst (η 4)}
      {r = fst r} {s = fst s} J₂.read-word (toSusp (S₊∙ 4) ∘ fst a)
      (funExt λ x → bottom (fst a x))
      M.walk north (isConnectedSubtr 4 2 (sphereConnected 5))
      (test (value M.walk) M.detected)
      where
      module M = Proof.Given v L R Q

    build : T.∥ Witness a ∥₁
    build = T.rec2 T.squash₁ (λ L R → T.map (realize L R)
      (Iso.fun ST.PathIdTrunc₀Iso product))
      (Iso.fun ST.PathIdTrunc₀Iso four) (Iso.fun ST.PathIdTrunc₀Iso relation)

abstract
  exists : T.∥ Σ[ v ∈ Rep ] Witness (fst v) ∥₁
  exists = T.rec T.squash₁ (λ v → T.map (v ,_) (For.build v)) (from-set Rim.y)
