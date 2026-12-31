{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyTwelveBits where

-- Use the selected Toda lifts for all three ninth-stem classes.
-- The composite H₁₂ P₁₂ vanishes because its scalar already kills
-- ν² in stem six. Neither argument chooses a sign for W₁₂.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInKer; isSurjective)
open import StableStems.Range using (module Stem)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import ThreeByThree using (Period)
open import ChosenCharts using (C)
open import ElevenLetterFibre using (James; Agreement; module L)
open import TwentyTwelveLift using (B)
open import TwentyTwelveLift public using (square)
import HopfKernel.Brunerie as Whitehead
import TwentyTwelveLift
import TwelveNuSquare
import HopfScalar
import JamesGap

A₁₂ = π'Gr 31 (S₊∙ 12)
c₁₂ = π'-comm 30 {A = S₊∙ 12}
P₁₂ = JamesGap.At.Current.attaching 10 29

private
  module W = Whitehead.Critical 10 using (w)
  V = Stem.G 6 15
  e = fst (Stem.step 6 14)
  d = fst (Stem.step 9 11)
  abstract
    lift₆ : isSurjective (suspMapπ'Hom {A = S₊∙ 22} 27)
    lift₆ x = T.∣ invEq e x , secEq e x ∣₁

    lift₉ : isSurjective (suspMapπ'Hom {A = S₊∙ 22} 30)
    lift₉ x = T.∣ invEq d x , secEq d x ∣₁

  module Scalar (g : GroupEquiv (C 2) V) (h : James) where
    module U = Chart 1 V g using (detect; generator; period)
    x = U.generator

    abstract
      live : ¬ (x ≡ 1π' 29)
      live q = snotz (U.detect 1 (GroupStr.·IdR (snd V) x ∙ q))

    module Test = HopfScalar.At.With.Test (S₊∙ 11) 21 W.w h 27 x
      (lift₆ x) live (U.period x) (TwelveNuSquare.zero x) using (zero)

    abstract
      vanishes : (u : fst B) → isInKer (L.H h 30) (fst P₁₂ u)
      vanishes u = Test.zero 30 u (lift₉ u) (square u)

module With (h : James) where
  abstract
    zero : (u : fst B) → isInKer (L.H h 30) (fst P₁₂ u)
    zero = Scalar.vanishes (sixth-stem 15) h

module On (h : James) (a : Agreement h) where
  open With h public
  H = L.H h 30
  private module Via = TwentyTwelveLift.On h a using (lift; order; read; section)

  abstract
    lift : (u : fst B) → T.∥ Σ[ x ∈ fst A₁₂ ] Period 2 A₁₂ x × (fst H x ≡ u) ∥₁
    lift u = T.∣ fst (Via.lift u) , Via.order u , fst (snd (Via.lift u)) ∣₁

    section : T.∥ Σ[ s ∈ GroupHom B A₁₂ ] ((u : fst B) → fst H (fst s u) ≡ u) ∥₁
    section = T.∣ Via.section , Via.read ∣₁
