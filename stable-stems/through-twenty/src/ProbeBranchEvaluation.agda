{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeBranchEvaluation where

-- Evaluate a labelled branch, and prove coherence using branch
-- representatives only inside the equality of the resulting roots.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import KappaNuSquare using (X)
open import TwentyChosenHalf using (half)
open import DyadicPowers using (dyadic)
open import StableTower using (T₁₂)
open import TwentyRelativeSelection using (Line)
import TwentyRelativeSelection as Select
import TwentyCalibratedRoot as Root
import ProbeCommonBase
import ProbeCommonTrial
import ProbeCommonBranches

private module G = GroupStr (snd X)
Solution = Σ[ x ∈ fst X ] dyadic X 1 x ≡ half

module Over (t : T₁₂) where
  open Root.Over t using (Test; Branch; tag) renaming (read to obs)
  open Select.Over.At.With t using (choose)
  open ProbeCommonBase.Over t using (Common)
  open ProbeCommonTrial.Over.At.Side t using (OK; module For)

  private
    module Value (i : Test) (y : Line) where
      value = choose (fst i) (snd (snd i)) (fst (snd i)) y
      Witness = Σ[ b ∈ Branch i ] (obs i b ≡ y) × (tag i b ≡ fst value)
      exists : T.∥ Witness ∥₁
      exists = snd value

  read : Test → Line → Solution
  read i y = fst (Value.value i y) ,
    Select.Over.At.With.double t (fst i) (snd (snd i)) y (Value.value i y)

  module At (i j : Test) (u w : Common) (p : ∣ u ∣₂ ≡ ∣ w ∣₂)
      (a : OK u (fst i)) (a′ : OK w (fst j))
      (s : For.Trial u (fst i) (snd (snd i))) (s′ : For.Trial w (fst j) (snd (snd j))) where
    private
      y = For.label u (fst i) (snd (snd i)) s
      z = For.label w (fst j) (snd (snd j)) s′
      module L = Value i y using (Witness; exists; value)
      module R = Value j z using (Witness; exists; value)
      abstract
        same : L.Witness → R.Witness → fst L.value ≡ fst R.value
        same (b , e , h) (d , f , k) = sym h
          ∙ ProbeCommonBranches.Over.coherent t i j b d u w p (a , s , sym e) (a′ , s′ , sym f)
          ∙ k
    abstract
      coherent : read i y ≡ read j z
      coherent = Σ≡Prop (λ x → G.is-set (dyadic X 1 x) half)
        {u = read i y} {v = read j z}
        (T.rec2 (G.is-set (fst L.value) (fst R.value)) same L.exists R.exists)
