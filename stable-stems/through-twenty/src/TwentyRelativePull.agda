{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativePull where

-- Restriction recovers the first six letters of the fourth stage.
-- This comparison holds for every realization of the adjusted rows.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-+ˡ; ≤-trans)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import SteenrodChains using (count; shift; all; good; isEmpty; parity)
open import SteenrodBasisCoverage using (True; entries)
open import AdamsStage using (Spots; module State; module Tests)
open import StableProfiles using (P2; P3; R3; P4; R4)
open import FreeSteenrodLayer using (module Layer)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module L; module J; module With; module Pull)
open import TwentyRelativeCertificate using (module Fixed; row-shape)
import AdamsContraction as Chain
import ColumnCoverage
open ST using (∣_∣₂)

open import Cubical.Data.List using (_++_)
import AdamsObservation as Obs
import ColumnTransport
import FiberBoundaryNaturality as Natural
import TwentyRelativeStage as Stage
open Stage using (module M)

private
  module A = Layer P4 41 using (Idx)
  high = Tests.high Q 22 tt
  i₄ : M.Idx → A.Idx
  i₄ i = fst i , <→<ᵗ (≤-trans (<ᵗ→< (snd i)) (5 , refl))

  bare : (i : ℕ) → i < count P4 → True (all (good P3 (shift P4 i)) (R4 i))
  bare = entries 11 (λ i → all (good P3 (shift P4 i)) (R4 i)) tt

  abstract
    same : (l : Bool) (i : M.Idx) → True (isEmpty (parity (R4 (fst i) ++ Fixed.outgoing l (fst i))))
    same true (0 , _) = tt
    same true (1 , _) = tt
    same true (2 , _) = tt
    same true (3 , _) = tt
    same true (4 , _) = tt
    same true (5 , _) = tt
    same false (0 , _) = tt
    same false (1 , _) = tt
    same false (2 , _) = tt
    same false (3 , _) = tt
    same false (4 , _) = tt
    same false (5 , _) = tt

    sends : (l : Bool) (i : M.Idx) → fst (With.Sub.map l (shift Q (fst i)))
      (L.expression (shift Q (fst i)) (R (fst i))) ≡ J.expression (shift Q (fst i)) (R4 (fst i))
    sends l i = ColumnCoverage.At.send (L.strand d) (J.strand d) (Fixed.row l)
      (With.Sub.map l d) (Pull.realizes l d) (R (fst i)) (row-shape (fst i) (<ᵗ→< (snd i)))
      ∙ ColumnTransport.Equality.equal (J.strand d) (R4 (fst i)) (Fixed.outgoing l (fst i)) (same l i)
      where d : ℕ
            d = shift Q (fst i)

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module U = With l using (module Sub; ψ)
  module C = On l X o
  module B = Obs.Build 41 32 (8 , refl) P3 P4 R4 tt bare X o ready using (module S; Y; Realization; δ; ok; high; mono)
  module T₀ = Stage.At l X o ready presented using (Realization)
  module F = Natural.Along B.S.q C.F.q C.j U.ψ

  module At (α : (x : typ X) → fst C.F.q (fst C.j x) ≡ fst U.ψ (fst B.S.q x))
    (φ : B.Y →∙ C.next) (formula : (z : typ B.Y) → fst φ z ≡ F.onFiber α z)
    (w : B.Realization) (v : T₀.Realization) where

    private
      inside : (i : M.Idx) → shift Q (fst i) ≤ 22
      inside i = high (fst i) (<ᵗ→< (snd i))
      module K = F.For α φ formula using (module Degree)

    abstract
      reads : (i : M.Idx) → ∣ fst (v i) ∘∙ φ ∣₂ ≡ ∣ fst (w (i₄ i)) ∣₂
      reads i = isInjective→isMono (B.δ d h) (B.mono d h)
        {x = ∣ fst (v i) ∘∙ φ ∣₂} {y = ∣ fst (w (i₄ i)) ∣₂}
        (sym (D.natural ∣ fst (v i) ∣₂) ∙ cong (fst (U.Sub.map d)) (snd (v i))
         ∙ sends l i ∙ sym (snd (w (i₄ i))))
        where
        d : ℕ
        d = shift Q (fst i)
        h : d ≤ 32
        h = B.high (fst i) (<ᵗ→< (snd (i₄ i)))
        module D = K.Degree.Range ℤ/2 (42 + d) 41 41 (isConnectedSubtr 43 1 (fst ready))
          J.connected (isConnectedSubtr 43 1 (C.connected (fst ready))) L.connected
          (B.ok d h) (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (inside i))) (19 , refl))
