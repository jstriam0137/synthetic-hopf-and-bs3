{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthChart where

-- The long class is P₆ρ₁₃. Any binary element whose suspension
-- has order four supplies the other generator after correction
-- along the long class.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)

private module CyclicLiftCorrection where
  -- A bounded-exponent extension by a cyclic group of maximal
  -- order admits a period-preserving adjustment of any given lift.
  -- Only equality of the image is needed to choose the correction.
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; isInjective→isMono)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ChosenCharts using (C)
  open IsGroupHom

  module Along {G H : Group₀} (c : Comm G) (f : GroupHom G H)
    (r k n : ℕ) (size : suc r · k ≡ suc n)
    (d : GroupHom (C (suc n)) G) (mono : isInjective d)
    (zero : (v : fst (C (suc n))) → isInKer f (fst d v)) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)
      module P = Chart n (C (suc n)) idGroupEquiv
      scale = Torsion.scale G c k
      abstract
        read : (x : fst G) → isInIm d x → Σ[ a ∈ fst (C (suc n)) ] fst d a ≡ x
        read x = T.rec (λ u v → Σ≡Prop (λ _ → A.is-set _ _)
          (isInjective→isMono d mono (snd u ∙ sym (snd v)))) (λ v → v)

        recover : (x : fst G) → Period (suc n) G x → (a : fst (C (suc n))) →
          fst d a ≡ fst scale x → Period (suc r) (C (suc n)) a
        recover x t a p = mono _ (homPresℤ· d a (pos (suc r))
          ∙ cong (pos (suc r) ℤ[ G ]·_) p ∙ sym (multiply G x (suc r) k)
          ∙ cong (λ z → pos z ℤ[ G ]· x) size ∙ t)

    abstract
      adjust : (x : fst G) → Period (suc n) G x → isInIm d (fst scale x) →
        Σ[ y ∈ fst G ] Period k G y × (fst f y ≡ fst f x)
      adjust x t w = let
        a , p = read (fst scale x) w
        b , q = P.divide r k size a (recover x t a p)
        u = fst d b
        good = sym (homPresℤ· d b (pos k)) ∙ cong (fst d) q ∙ p
        in x A.· A.inv u ,
          (pres· (snd scale) x _ ∙ cong (fst scale x A.·_)
            (presinv (snd scale) u ∙ cong A.inv good) ∙ A.·InvR _) ,
          (pres· (snd f) x _ ∙ cong (fst f x B.·_)
            (presinv (snd f) u ∙ cong B.inv (zero b) ∙ GroupTheory.inv1g H) ∙ B.·IdR _)

open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import DyadicScale using (doubles)
open import ChosenCharts using (C; _⊕_)
open import KernelLabels using (widen)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper)
open import CyclicDyadicPair using (Independent)
open import TwentySeventhCut using (A₆; A₇; E₆; c₆; c₇; six)
open import TwentySixthLine using (d; monic; vanishing; cover)
import DyadicPairAtLevel

Binary = Torsion.group A₆ c₆ 32
Model = C 32 ⊕ C 4

Short : fst A₆ → Type₀
Short y = Period 4 A₆ y × (¬ Period 2 A₇ (fst E₆ y))

module L = Chart 31 (C 32) idGroupEquiv
long = fst d L.generator

module At (low : Lower {A₆} 128 c₆) (b : Upper {A₇} 8 c₇) where
  private
    mono = monic low b
    module V = CyclicLiftCorrection.Along c₆ E₆ 7 4 31 refl d mono vanishing

  abstract
    order : Period 32 A₆ long
    order = send {n = 32} d _ (L.period _)

    live : ¬ Period 16 A₆ long
    live t = snotz (L.detect 16 (mono _ (homPresℤ· d L.generator (pos 16) ∙ t)))

    correct : (x : fst A₆) → Period 32 A₆ x → Period 4 A₇ (fst E₆ x) →
      ¬ Period 2 A₇ (fst E₆ x) → Σ[ y ∈ fst A₆ ] Short y × (fst E₆ y ≡ fst E₆ x)
    correct x t r w = let
      p = send {n = 32} (Torsion.scale A₆ c₆ 4) x t
      y , u , q = V.adjust x t (cover 5 _ p (homPresℤ· E₆ x (pos 4) ∙ r))
      in y , (u , λ z → w (cong (pos 2 ℤ[ A₇ ]·_) (sym q) ∙ z)) , q

  module With (y : fst A₆) (p : Short y) where
    private
      abstract
        killed : isInKer E₆ (pos 16 ℤ[ A₆ ]· long)
        killed = homPresℤ· E₆ long (pos 16)
          ∙ cong (pos 16 ℤ[ A₇ ]·_) (vanishing L.generator) ∙ rUnitℤ· A₇ (pos 16)

        basis : Independent A₆ 4 1 long y
        basis = (doubles A₆ 5 long ∙ order) , (doubles A₆ 2 y ∙ fst p) ,
          (λ t → live (sym (doubles A₆ 4 long) ∙ t)) ,
          (λ t → snd p (send {n = 2} E₆ y (sym (doubles A₆ 1 y) ∙ t))) ,
          (λ t → snd p (sym (homPresℤ· E₆ y (pos 2))
            ∙ cong (fst E₆) (sym (doubles A₆ 1 y) ∙ sym t ∙ doubles A₆ 4 long) ∙ killed))
      module W = DyadicPairAtLevel.At 4 1 30 2 refl refl c₆ 5 (six b)
        long y order (widen A₆ 2 5 (3 , refl) y (fst p)) basis

    open W public using (chart; first; second)
