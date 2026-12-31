{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeSelection where

-- For a fixed realization, each reading in H⁶³(D) specifies a
-- unique fourth root. Any realization admitting one branch is enough.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module BinaryObservationChoice where
  -- An observation with two possible readings labels two distinct
  -- values. Neither a decidable equality on the values nor a choice of
  -- a realizing map is required to select the value for each reading.
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty

  module On {Y : Type₀} (r s : Y) (cases : (y : Y) → T.∥ (y ≡ r) ⊎ (y ≡ s) ∥₁) where
    private
      module Pair (z w y : Y) (d : ¬ (z ≡ w)) where
        Out = (z ≡ y) ⊎ (w ≡ y)

        cover : (z ≡ r) ⊎ (z ≡ s) → (w ≡ r) ⊎ (w ≡ s) → (y ≡ r) ⊎ (y ≡ s) → Out
        cover (inl a) (inl b) _ = Empty.rec (d (a ∙ sym b))
        cover (inr a) (inr b) _ = Empty.rec (d (a ∙ sym b))
        cover (inl a) (inr b) (inl c) = inl (a ∙ sym c)
        cover (inl a) (inr b) (inr c) = inr (b ∙ sym c)
        cover (inr a) (inl b) (inl c) = inr (b ∙ sym c)
        cover (inr a) (inl b) (inr c) = inl (a ∙ sym c)

        abstract
          covers : T.∥ Out ∥₁
          covers = T.rec2 T.squash₁ (λ a b → T.map (cover a b) (cases y)) (cases z) (cases w)

    module At {A X : Type₀} (set : isSet X) (read : A → Y) (value : A → X)
      (other : (a : A) → T.∥ Σ[ b ∈ A ] ¬ (value b ≡ value a) ∥₁)
      (separate : (a b : A) → read a ≡ read b → value a ≡ value b) where
      Witness : Y → X → Type₀
      Witness y x = T.∥ Σ[ a ∈ A ] (read a ≡ y) × (value a ≡ x) ∥₁
      Point : Y → Type₀
      Point y = Σ[ x ∈ X ] Witness y x

      abstract
        unique : (y : Y) → isProp (Point y)
        unique y (x , p) (x′ , q) = Σ≡Prop (λ _ → T.squash₁) (T.rec2 (set _ _)
          (λ { (a , i , m) (b , j , n) → sym m ∙ separate a b (i ∙ sym j) ∙ n }) p q)

        choose : (y : Y) → T.∥ A ∥₁ → Point y
        choose y = T.rec (unique y) (λ a → T.rec (unique y) (λ { (b , d) →
          T.rec (unique y) (λ
            { (inl i) → value a , T.∣ a , i , refl ∣₁
            ; (inr j) → value b , T.∣ b , j , refl ∣₁ })
            (Pair.covers (read a) (read b) y (λ p → d (separate b a (sym p)))) }) (other a))

        same : isSet Y → (a b : A) → value a ≡ value b → read a ≡ read b
        same sy a b h = T.rec (sy _ _) (λ { (c , n) → T.rec (sy _ _)
          (λ { (inl p) → p ; (inr p) → Empty.rec (n (separate c b p ∙ sym h)) })
          (Pair.covers (read a) (read c) (read b) (λ q → n (separate c a (sym q)))) })
          (other a)

open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import ThreeCellNormalized using (D)
open import ThreeCellLines using (third)
open import SeparatedCells using (H)
open import StableTower using (T₁₂)
open import DyadicPowers using (dyadic)
open import KappaNuSquare using (X)
open import HopfWitnesses using (suspended)
open import TwentyChosenHalf using (half)

import ThreeCellGenerators
import TwentyRelativeBranches
import TwentyRelativeStart

Line = H 63 D

private
  module L = BinaryObservationChoice.On (0ₕ∙ 63) third (ThreeCellGenerators.With.top-cases suspended)
    using (module At)
  module G = GroupStr (snd X)

module Over (t : T₁₂) where
  open TwentyRelativeStart.Over t public using (Start; Realization)
  module At (v : Realization) where
    module R = TwentyRelativeBranches.Over.At t v
    open R public using (Branch; tag; read; module A; begin)
    open A public using (Observation)

    module With (e : Observation) where
      private module C = L.At G.is-set (read e) tag R.other (R.equal e)
      open C public using (Point; Witness; unique)

      abstract
        same : (b c : Branch) → tag b ≡ tag c → read e b ≡ read e c
        same = C.same ST.squash₂

        value : T.∥ Branch ∥₁ → (y : Line) → Point y
        value z y = C.choose y z

        choose : T.∥ Start v ∥₁ → (y : Line) → Point y
        choose a = value (T.rec T.squash₁ begin a)

        double : (y : Line) (z : Point y) → dyadic X 1 (fst z) ≡ half
        double y (a , w) = T.rec (G.is-set _ _) (λ { (b , _ , p) →
          cong (dyadic X 1) (sym p) ∙ snd (snd (fst b)) }) w

        representative : (z : Branch) → Point (read e z)
        representative z = tag z , T.∣ z , refl , refl ∣₁

  Test : Type₀
  Test = Σ[ v ∈ Realization ] T.∥ Start v ∥₁ × At.Observation v

  abstract
    exists : T.∥ Test ∥₁
    exists = T.rec T.squash₁ (λ { (v , a) → T.map
      (λ e → v , T.∣ a ∣₁ , e) (At.A.exists v) }) (TwentyRelativeStart.Over.exists t)

    root : Test → Line → fst X
    root (v , a , e) y = fst (At.With.choose v e a y)

    double : (i : Test) (y : Line) → dyadic X 1 (root i y) ≡ half
    double (v , a , e) y = At.With.double v e y (At.With.choose v e a y)
