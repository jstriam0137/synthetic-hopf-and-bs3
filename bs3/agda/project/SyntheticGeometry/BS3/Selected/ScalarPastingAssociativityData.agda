{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarPastingAssociativityData where

-- Ordinary complete naturality-diagram data. Its contractions vary
-- endpoints, edges and whole faces together; they assert no uniqueness
-- for an arbitrary fixed target square or higher path fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.ScalarNaturalityPasting as Paste

module Step {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) {x y : X} (u : x ≡ y) where
  Data : Type ℓY
  Data = Σ[ start ∈ singl (f x) ] Σ[ finish ∈ singl (fst start) ]
    Σ[ after ∈ f y ≡ fst finish ] (cong f u ∙ after ≡ snd start ∙ snd finish)
  start finish : Data → Y
  start d = fst (fst d)
  finish d = fst (fst (snd d))
  before : (d : Data) → f x ≡ start d
  before d = snd (fst d)
  after : (d : Data) → f y ≡ finish d
  after d = fst (snd (snd d))
  target : (d : Data) → start d ≡ finish d
  target d = snd (fst (snd d))
  face : (d : Data) → cong f u ∙ after d ≡ before d ∙ target d
  face d = snd (snd (snd d))
  contractible : isContr Data
  contractible = isContrΣ (isContrSingl (f x)) (λ a →
    isContrΣ (isContrSingl (fst a)) (λ b →
      equivIsEquiv (compPathlEquiv (cong f u)) .equiv-proof (snd a ∙ snd b)))

point-step : ∀ {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) (x : X) → Step.Data f (refl {x = x})
point-step f x = (f x , refl) , (f x , refl) , refl , refl

module Diagram {ℓX ℓY ℓZ ℓW} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ} {W : Type ℓW}
  (f : X → Y) (g : Y → Z) (h : Z → W) (x : X) where
  Data : Type (ℓ-max ℓX (ℓ-max ℓY (ℓ-max ℓZ ℓW)))
  Data = Σ[ initial ∈ singl x ] Σ[ first ∈ Step.Data f (snd initial) ]
    Σ[ second ∈ Step.Data g (Step.target f (snd initial) first) ]
      Step.Data h (Step.target g (Step.target f (snd initial) first) second)
  contractible : isContr Data
  contractible = isContrΣ (isContrSingl x) (λ initial →
    isContrΣ (Step.contractible f (snd initial)) (λ first →
      isContrΣ (Step.contractible g (Step.target f (snd initial) first)) (λ second →
        Step.contractible h (Step.target g (Step.target f (snd initial) first) second))))
  point : Data
  point = (x , refl) , point-step f x , point-step g (f x) , point-step h (g (f x))

  module At (d : Data) where
    initial = fst d
    first = fst (snd d)
    second = fst (snd (snd d))
    third = snd (snd (snd d))
    u = snd initial
    module First = Step f u
    v = First.target first
    module Second = Step g v
    w = Second.target second
    module Third = Step h w
    z = Third.target third
    module P = Paste.Three f g h u v w z
      (First.before first) (First.after first)
      (Second.before second) (Second.after second)
      (Third.before third) (Third.after third)
      (First.face first) (Second.face second) (Third.face third)
      using (left; right; δ₀; δ₁; Statement)

  Statement : Data → Type ℓW
  Statement d = At.P.Statement d
  from-point : Statement point → (d : Data) → Statement d
  from-point base d = subst Statement
    (sym (contractible .snd point) ∙ contractible .snd d) base
