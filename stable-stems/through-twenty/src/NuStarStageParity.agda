{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarStageParity where

-- Evaluate the first track in the second James stage on S¹⁵.
-- An odd degree in the fibre gives an odd ν-coordinate after composition.
open import Cubical.Foundations.Prelude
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
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import LowProducts using (ν)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StableStems.Third using (third-stem-at-one)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import FifteenSquareMark using (twice-square)
import FifteenSquareLive
open import EighteenUpperParity using (h; module L; module P; live; line)
import CyclicParity
import StemSeven.EtaPre as Pre
import StemSeven.JamesStage as Stage
import HopfKernel.Brunerie as W
import HigherStems.Toda as Toda
import TodaOrientedBoundary as Bound
import JamesInvariant
open IsGroupHom
open ST using (∣_∣₂)

module J = JamesInvariant.James 13 30 (10 , refl) (9 , refl)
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

  p = π'∘∙Hom 28 w
  before = Pre.With.At.by (ν 23) (S₊∙ 29)
  after = Pre.With.At.by (ν 23) M.Q.fib
  test = compGroupHom before P.parity

  abstract
    on-basis : fst test ∣ idfun∙ (S₊∙ 29) ∣₂ ≡ L.marked
    on-basis = kerGroup≡ L.L.scale (cong (fst P.t)
      (cong ∣_∣₂ (∘∙-idʳ (ν 24)) ∙ sym (third-stem-at-one 24)))

    even : (x : fst K.Z) → isInKer test x → isInKer p x
    even = CyclicParity.At.even p test (degree-basis 28) line
      ∣ idfun∙ _ ∣₂ L.marked ∣ w ∣₂ (degree-basis-at-one 28) L.value
      (cong ∣_∣₂ (∘∙-idˡ w)) on-basis twice-square

    odd : (v : fst K.F) → fst (M.Q.fib→A 28) v ≡ ∣ w ∣₂ →
      (x : fst J.V) → fst after v ≡ fst J.δ x → ¬ isInKer h (fst read x)
    odd v t x eq z = FifteenSquareLive.nonzero
      (sym t ∙ cong (fst (M.Q.fib→A 28)) (sym sec) ∙ K.Previous.Previous.agrees a
        ∙ even a (cong (fst P.parity) value ∙ z))
      where
      a : fst K.Z
      a = invEq (fst K.rim-equiv) v
      sec : fst (fst K.rim-equiv) a ≡ v
      sec = secEq (fst K.rim-equiv) v
      value : fst before a ≡ fst J.H (fst read x)
      value = sym (retEq (fst J.rim-equiv) (fst before a))
        ∙ cong (invEq (fst J.rim-equiv)) (Pre.With.commute (ν 23) M.rim a
          ∙ cong (fst after) sec ∙ eq ∙ sym (J.value x))
        ∙ retEq (fst J.rim-equiv) _

module Pair (f : S₊∙ 22 →∙ S₊∙ 15) (g : S₊∙ 29 →∙ S₊∙ 22)
    (product : ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂) where
  module B = Toda.Bracket (j ∘∙ f) g (ν 24)
  module A = GroupStr (snd J.V)
  abstract
    detects : (x : fst J.V) → B.Member x → ¬ isInKer h (fst read (A.inv x))
    detects x m z = T.rec Empty.isProp⊥ (λ { (v , t , r) → odd ∣ v ∣₂
      (t ∙ product) (A.inv x) r z }) (Bound.witness 31 j stage connected f g (ν 24) x m)
