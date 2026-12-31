{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenThroughSeven where

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module ParityBridge where
  -- A retracted kernel and a single parity condition on its image
  -- describe X. Passing to the parity kernel halves the long factor
  -- and preserves the specified axis.
  open import Cubical.Foundations.Prelude hiding (lower; lift)
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import ThreeByThree using (Period)
  import ParityKernelChart
  import RetractedKernel
  open IsGroupHom

  module At (k n : ℕ) (size : suc (suc k) · 2 ≡ suc n)
      (L : Group₀) (halves : (v : fst L) → T.∥ Σ[ u ∈ fst L ] GroupStr._·_ (snd L) u u ≡ v ∥₁) where
    module P = ParityKernelChart.At k n size L halves

    module Marked {A X Z U : Group₀}
      (i : GroupHom A X) (r : GroupHom X A) (t : GroupHom X Z)
      (d : GroupHom Z U) (b : GroupEquiv P.Whole Z)
      (recover : (x : fst A) → fst r (fst i x) ≡ x)
      (off : (x : fst A) → isInKer t (fst i x))
      (low : (x : fst X) → isInKer t x → isInIm i x)
      (bit : (x : fst Z) → Period 2 U (fst d x))
      (nz : ¬ ((x : fst Z) → isInKer d x))
      (annihilate : (x : fst X) → isInKer d (fst t x))
      (high : (x : fst Z) → isInKer d x → isInIm t x)
      (ignored : isInKer d (fst (fst b) P.mark)) where

      private
        a = GroupEquiv→GroupHom b
        v = GroupEquiv→GroupHom (invGroupEquiv b)
        u = compGroupHom t v
        f = compGroupHom a d
        abstract
          reflect : (x : fst Z) → isInKer v x → x ≡ GroupStr.1g (snd Z)
          reflect x t = sym (secEq (fst b) x) ∙ cong (fst a) t ∙ pres1 (snd a)

          first : (x : fst A) → isInKer u (fst i x)
          first x = cong (fst v) (off x) ∙ pres1 (snd v)

          lower : (x : fst X) → isInKer u x → isInIm i x
          lower x z = low x (reflect (fst t x) z)

          nonzero : ¬ ((x : fst P.Whole) → isInKer f x)
          nonzero t = nz λ y → cong (fst d) (sym (secEq (fst b) y)) ∙ t (fst v y)

          vanish : (x : fst X) → isInKer f (fst u x)
          vanish x = cong (fst d) (secEq (fst b) (fst t x)) ∙ annihilate x

          lift : (x : fst P.Whole) → isInKer f x → isInIm u x
          lift x z = T.map (λ { (y , s) → y , cong (fst v) s ∙ retEq (fst b) x }) (high (fst a x) z)

        module R = RetractedKernel.At i r u f recover first lower vanish lift
        module Shrink = P.For f (λ x → bit (fst a x)) nonzero ignored

      chart : GroupEquiv (DirProd A P.Reduced) X
      chart = compGroupEquiv (GroupEquivDirProd idGroupEquiv Shrink.chart) R.chart

      abstract
        axis : (x : fst A) → fst (fst chart) (x , GroupStr.1g (snd P.Reduced)) ≡ fst i x
        axis x = cong (λ z → fst (fst R.chart) (x , z)) (pres1 (snd Shrink.chart)) ∙ R.axis x

        marked : (x : fst A) → fst t (fst (fst chart) (x , P.short)) ≡ fst a P.mark
        marked x = sym (secEq (fst b) _) ∙ cong (fst a)
          (R.marked (x , fst (fst Shrink.chart) P.short) ∙ Shrink.marked)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import ChosenCharts using (C; _⊕_)
open import SplitKernel using (Klein)
open import FifteenStructure using (L)
open import FifteenSigmaColumn using (up)
open import FifteenThroughEleven using (Odd; Small)
open import FifteenTwelfthPassage using (step; E₁₁; E₁₂)
import FifteenTwelfthPassage as Passage
import FifteenThroughThirteen as Last
import FifteenMiddleKernel

import FifteenBinary as Base
open IsGroupHom

private
  abstract
    mono : {A B : Group₀} (e : GroupEquiv A B) → isInjective (GroupEquiv→GroupHom e)
    mono e x z = sym (retEq (fst e) x) ∙ cong (invEq (fst e))
      (z ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

abstract
  injective : isInjective up
  injective x t = mono step x (Passage.injective (fst E₁₁ x)
    (mono Last.stable (fst E₁₂ (fst E₁₁ x)) t))

module Kernel = FifteenMiddleKernel.At injective
open Kernel public using (live₉; live₁₀)
module Charts = ParityBridge.At 6 15 refl L Base.halves

G₇ = Klein ⊕ ((C 8 ⊕ C 2) ⊕ Odd)
G₈ = Klein ⊕ G₇
G₉ = Klein ⊕ Small
G₁₀ = C 2 ⊕ Small
