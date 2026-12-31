{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyChosenEleven where

-- Two desuspended Whitehead products and the stable summand on S¹¹.
-- Suspending the stable splitting on S⁹ twice gives an intrinsic
-- product decomposition. A stable chart fixes its last coordinate.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module TwentyElevenIntegral where
  -- The two ninth-stem Whitehead directions desuspend to S¹¹.
  -- The resulting size bound enters the splitting in TwentyChosenEleven.
  import Cubical.HITs.PropositionalTruncation as T
  open import ChosenCharts using (C; _⊕_; K)
  open import ElevenLetterFibre using (James; Agreement; extension)
  open import MuClassification using (Candidate; exists)
  open import TwentyElevenAxes using (module Basis; Long; long)
  open import TwentyRimBound using (A)
  open import TwentyCentralFactors using (module OnEleven)

  Eleven = K ⊕ C 24

  module With (h : James) (a : Agreement h) (u : Candidate) (t : Long) where
    private
      module V = Basis.Given u h a
      module D = V.With t
      module S = OnEleven K D.exponent D.chart
    chart : GroupEquiv Eleven (A 11)
    chart = S.chart

  abstract
    thirty-one-eleven : T.∥ GroupEquiv Eleven (A 11) ∥₁
    thirty-one-eleven = T.rec2 T.squash₁ (λ { (h , a) u → T.map (With.chart h a u) long })
      extension exists

open import Cubical.Algebra.Group.MorphismProperties

private module FiniteSectionChart where
  -- Two independent subgroups of finite complementary size give a splitting.
  -- The enumeration is used only to prove that their sum is onto.
  open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; compEquiv)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Sigma using (≡-×)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import StemSeven.TorsionTransfer using (Comm)
  open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
  open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
  open import CyclicStabilization using (combine)
  open import StemThree.BoundExhaustion using (exhausts)
  open IsGroupHom

  module At {K B X C : Group₀} (comm : Comm B)
    (i : GroupHom K B) (p : GroupHom B X) (s : GroupHom X B)
    (mono : isInjective i) (zero : (k : fst K) → isInKer p (fst i k))
    (section : (x : fst X) → fst p (fst s x) ≡ x)
    (e : T.∥ GroupEquiv C X ∥₁) (n : ℕ) (order : Fin n ≃ fst (DirProd K C))
    (size : T.∥ GroupEquiv (DirProd K C) B ∥₁) where
    private
      module A = GroupStr (snd B)
      module V = GroupStr (snd X)
      m = combine comm i s
      table : GroupEquiv C X → Fin n ≃ fst (DirProd K X)
      table t = compEquiv order (fst (GroupEquivDirProd idGroupEquiv t))
      abstract
        small : Bound n (fst B)
        small = T.rec (isPropBound _ _) (λ t →
          equivalence-bound (fst t) (equivalence-bound order (fin-bound n))) size

        projects : (k : fst K) (y : fst X) → fst p (fst m (k , y)) ≡ y
        projects k y = pres· (snd p) (fst i k) (fst s y)
          ∙ cong₂ V._·_ (zero k) (section y) ∙ V.·IdL _

        injective : isInjective m
        injective (k , y) t = ≡-× (mono k (sym (A.·IdR _)
          ∙ cong (fst i k A.·_) (sym (pres1 (snd s)) ∙ cong (fst s) (sym q)) ∙ t)) q
          where
          q : y ≡ V.1g
          q = sym (projects k y) ∙ cong (fst p) t ∙ pres1 (snd p)

        onto : isSurjective m
        onto z = T.rec T.squash₁ (λ t → let d = table t in
          T.map (λ { (v , r) → fst d v , r }) (exhausts small (λ v → fst m (fst d v))
            (λ {v} {w} r → sym (retEq d v) ∙ cong (invEq d) (isInjective→isMono m injective r)
              ∙ retEq d w) z)) e

    chart : GroupEquiv (DirProd K X) B
    chart = BijectionIsoToGroupEquiv (bijIso m injective onto)

    abstract
      reads : (k : fst K) (y : fst X) → fst p (fst (fst chart) (k , y)) ≡ y
      reads = projects

      first : (k : fst K) → fst (fst chart) (k , V.1g) ≡ fst i k
      first k = cong (fst i k A.·_) (pres1 (snd s)) ∙ A.·IdR _

      last : (y : fst X) → fst (fst chart) (GroupStr.1g (snd K) , y) ≡ fst s y
      last y = cong (A._· fst s y) (pres1 (snd i)) ∙ A.·IdL _

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import TwentyIntegral using (merely-cyclic)
open import ChosenCharts using (C; K)
open import KappaNuSquare using (X)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import TwentyElevenAxes using (module GivenBasis)
open TwentyElevenIntegral using (Eleven; thirty-one-eleven)
open import TwentyRimBound using (A; c)
open import TwentyStableReturn using (st₁₁; s₁₁; section₁₁)
open import ChosenElevenLetters using (h; agreement)
import ChosenNinthCube as N

import IndexedSuspensions as I
open IsGroupHom

module Marks = GivenBasis N.basis N.cube
module Over = Marks.Given h agreement
open Over.R public using (axes; reads; injective)

private
  order : Fin 96 ≃ fst Eleven
  order = compEquiv (invEquiv (factorEquiv {4} {24}))
    (≃-× (invEquiv (factorEquiv {2} {2})) (idEquiv _))

abstract
  killed : (k : fst K) → isInKer st₁₁ (fst axes k)
  killed k = I.Classes.unpack 65 45 _ _ (split 30 10 2 33 (fst axes k))
    ∙ cong (fst (iterate 32 12 33)) (Over.killed k) ∙ pres1 (snd (iterate 32 12 33))

module Intrinsic where
  open FiniteSectionChart.At (c 11) axes st₁₁ s₁₁ injective killed section₁₁
    (merely-cyclic 24) 96 order thirty-one-eleven public using (chart; first; last)
    renaming (reads to stable)

module With (e : GroupEquiv (C 24) X) where
  chart : GroupEquiv Eleven (A 11)
  chart = compGroupEquiv (GroupEquivDirProd idGroupEquiv e) Intrinsic.chart

  abstract
    stable : (k : fst K) (y : fst (C 24)) → fst st₁₁ (fst (fst chart) (k , y)) ≡ fst (fst e) y
    stable k y = Intrinsic.stable k (fst (fst e) y)
    first : (k : fst K) → fst (fst chart) (k , GroupStr.1g (snd (C 24))) ≡ fst axes k
    first k = cong (λ z → fst (fst Intrinsic.chart) (k , z)) (pres1 (snd e)) ∙ Intrinsic.first k
    last : (y : fst (C 24)) → fst (fst chart) (GroupStr.1g (snd K) , y) ≡ fst s₁₁ (fst (fst e) y)
    last y = Intrinsic.last (fst (fst e) y)
