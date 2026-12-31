{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaStageBoundary where

-- The first null in this bracket fills the Whitehead square in the
-- second James stage. The attaching sphere is an integral line.
-- Computing the connecting morphism there detects the odd coefficient.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module EtaRimParity where
  -- Precomposition by η detects the parity of the coefficient on an
  -- integral sphere. Any involution factors through this parity.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.ClassicalLow using (first; first-at-one)
  open import LowProducts using (η)
  open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
  import StemSeven.EtaPre as Pre
  import StemThree.CyclicPower as Power
  import CyclicParity
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open IsGroupHom
  open ST using (∣_∣₂)

  module At {X : Pointed₀} (w : S₊∙ 29 →∙ X)
      (period : pos 2 ℤ[ π'Gr 28 X ]· ∣ w ∣₂ ≡ 1π' 29) where
    module A = GroupStr (snd (π'Gr 28 X))
    p = π'∘∙Hom 28 w
    h = Pre.With.At.by (η 25) (S₊∙ 29)
    private
      module Via (u : S₊∙ 29 →∙ S₊∙ 28) (t : fst (fst (first 26)) (1 , tt) ≡ ∣ suspMap 28 u ∣₂) where
        v = Pre.With.At.by u (S₊∙ 29)
        abstract
          even : (x : π' 29 (S₊∙ 29)) → isInKer v x → isInKer p x
          even = CyclicParity.At.even p v (degree-basis 28) (first 26)
            ∣ idfun∙ (S₊∙ 29) ∣₂ ∣ suspMap 28 u ∣₂ ∣ w ∣₂
            (degree-basis-at-one 28) t (cong ∣_∣₂ (∘∙-idˡ w))
            (cong ∣_∣₂ (∘∙-idʳ (suspMap 28 u))) period
    abstract
      even : (x : π' 29 (S₊∙ 29)) → isInKer h x → isInKer p x
      even = Via.even (η 25) (first-at-one 26)

private module RimParityCore where
  open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open IsGroupHom

  abstract
    detects : {A B C D X : Group₀}
      (r : GroupEquiv A B) (s : GroupEquiv C D)
      (h : GroupHom A C) (k : GroupHom B D) (p : GroupHom A X) (q : GroupHom B X)
      (forget : (x : fst A) → fst q (fst (fst r) x) ≡ fst p x)
      (square : (x : fst A) → fst (fst s) (fst h x) ≡ fst k (fst (fst r) x))
      (even : (x : fst A) → isInKer h x → isInKer p x)
      (a : fst X) (live : ¬ (a ≡ GroupStr.1g (snd X))) (v : fst B) → fst q v ≡ a → ¬ isInKer k v
    detects r s h k p q forget square even a live v t e =
      let y = invEq (fst r) v
          z = secEq (fst r) v
      in live (sym t ∙ cong (fst q) (sym z) ∙ forget y ∙ even y
        (sym (retEq (fst s) (fst h y))
          ∙ cong (invEq (fst s)) (square y ∙ cong (fst k) z ∙ e)
          ∙ pres1 (snd (invGroupEquiv s))))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import LowProducts using (η)
import StemSeven.EtaPre as Pre
import StemSeven.JamesStage as Stage
import HopfKernel.Brunerie as W
import HigherStems.Toda as Toda

import TodaOrientedBoundary as Bound
import JamesInvariant
open IsGroupHom
open ST using (∣_∣₂)

module J = JamesInvariant.James 13 28 (12 , refl) (11 , refl)
module K = JamesInvariant.James 13 27 (13 , refl) (12 , refl)
module M = Stage.At 13
w = W.Critical.w 13
j = M.bottom
read = GroupEquiv→GroupHom J.read-equiv

private
  abstract
    connected : isConnectedFun 3 (fst j)
    connected = isConnectedFun≤ 3 30 _ (27 , refl) (inrConnected 30 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
      (isConnected→isConnectedFun 30 (isConnectedRetractFromIso 30
        (IsoSphereJoin 14 14) (sphereConnected 29))))

    stage : isConnected 3 (typ M.stage)
    stage = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst j) (λ _ → tt) 2
      (isConnectedFun≤ 2 3 _ (1 , refl) connected)
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 13 (sphereConnected 15))))

    collapse : isInKer (M.Q.A→B 28) ∣ w ∣₂
    collapse = M.Q.Im-fib→A⊂Ker-A→B 28 ∣ w ∣₂ T.∣ ∣ M.rim ∘∙ idfun∙ (S₊∙ 29) ∣₂ ,
      K.Previous.Previous.agrees ∣ idfun∙ _ ∣₂ ∙ cong ∣_∣₂ (∘∙-idˡ w) ∣₁

    vanish : (x : fst J.V) → isInKer J.H (fst read x) →
      isInKer J.δ (GroupStr.inv (snd J.V) x)
    vanish x p = presinv (snd J.δ) x ∙ cong (GroupStr.inv (snd J.F))
      (sym (J.value x) ∙ cong (fst (fst J.rim-equiv)) p ∙ pres1 (snd J.rim-equiv))
      ∙ GroupTheory.inv1g J.F

module At (period : pos 2 ℤ[ π'Gr 28 (S₊∙ 15) ]· ∣ w ∣₂ ≡ 1π' 29)
    (live : ¬ (∣ w ∣₂ ≡ 1π' 29)) where
  private
    module A = EtaRimParity.At w period
    k = Pre.With.At.by (η 25) M.Q.fib

    abstract
      detects : (v : fst K.F) → fst (M.Q.fib→A 28) v ≡ ∣ w ∣₂ → ¬ isInKer k v
      detects = RimParityCore.detects K.rim-equiv J.rim-equiv A.h k A.p (M.Q.fib→A 28)
        K.Previous.Previous.agrees (Pre.With.commute (η 25) M.rim) A.even ∣ w ∣₂ live

  module Pair (f : S₊∙ 22 →∙ S₊∙ 15) (g : S₊∙ 29 →∙ S₊∙ 22)
      (product : ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂) where
    module B = Toda.Bracket (j ∘∙ f) g (η 26)
    abstract
      exists : ∣ g ∘∙ η 26 ∣₂ ≡ 1π' 30 → T.∥ B.Candidate ∥₁
      exists = B.from-null-classes (cong ∣_∣₂ (∘∙-assoc j f g)
        ∙ cong (fst (M.Q.A→B 28)) product ∙ collapse)

      detects-H : (x : fst J.V) → B.Member x → ¬ isInKer J.H (fst read x)
      detects-H x m p = T.rec Empty.isProp⊥ (λ { (v , t , r) → detects ∣ v ∣₂
        (t ∙ product) (r ∙ vanish x p) }) (Bound.witness 29 j stage connected f g (η 26) x m)
