{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenMarked where

-- A specified binary chart in stem eighteen. The first coordinate
-- is the chosen Toda value ν*, the second is the last line of the
-- tower. We specify the image of both generators.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StableTower
open import NuStarPrimary using (A; module P)
open import NuStarChoice using (ν*; represents)
open import EighteenBinary using (C; e; h; comm; module Model)
open import DyadicPowers using (module Op)
open import CyclicDyadicPair using (Independent)
open import HigherBinary using (module Stem18)
open import SeparatedQuotients using (bounded)
import EighteenUpper
import EighteenTail
import EighteenBinary
import StableTimeline
import StableDivision
import StableTowerUniqueness
import BinaryImageUniqueness
import TowerPrimary
import ConnectedChoice
import DoubledSigmaEvery
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₁₀)
  open EighteenTail.Over t using (f₁₀; hit; sees; module L₁₀)

  Tenth : fst A → Type
  Tenth x = T.∥ Σ[ v ∈ π' 64 X₁₀ ] (¬ isInKer L₁₀.r v) × (fst f₁₀ v ≡ x) ∥₁

  private
    abstract
      bound : ImageBound 2 (fst f₁₀)
      bound = TowerPrimary.count-at (StableTimeline.Suffix.tower₁₀ t) 61 (StableDivision.positive t 17 (2 , refl))
        f₁₀ (bounded 6 f₁₀ (λ x → Stem18.exponent (fst f₁₀ x)))

  abstract
    exists : T.∥ Σ[ x ∈ fst A ] Tenth x ∥₁
    exists = T.map (λ { (v , nz) → fst f₁₀ ∣ v ∣₂ , T.∣ ∣ v ∣₂ , nz , refl ∣₁ }) hit

    unique : (x y : fst A) → Tenth x → Tenth y → x ≡ y
    unique x y p q = T.rec2 (Op.is-set A _ _) (λ { (v , n , a) (w , m , b) →
      sym a ∙ BinaryImageUniqueness.unique (Op.is-set A) (fst f₁₀) bound (1π' 64 {A = X₁₀}) v w
        (λ z → n (sees v (z ∙ pres1 (snd f₁₀)))) (λ z → m (sees w (z ∙ pres1 (snd f₁₀)))) ∙ b }) p q

private
  module Choice = ConnectedChoice.Family {I = T₁₂} {X = fst A}
    exists₁₂ StableTowerUniqueness.step₁₂ (Op.is-set A) Over.Tenth (λ _ _ → T.squash₁)
    using (Holds; on; select)
  abstract
    singleton : isContr (Σ[ x ∈ fst A ] Choice.Holds x)
    singleton = Choice.select Over.unique (T.rec T.squash₁ (λ t →
      T.map (λ { (x , m) → x , T.∣ t , m ∣₁ }) (Over.exists t)) exists₁₂)

last : fst A
last = fst (fst singleton)

private
  abstract
    prop : isProp (Independent A 2 0 ν* last)
    prop = isProp× (Op.is-set A _ _) (isProp× (Op.is-set A _ _)
      (isProp× (isPropΠ λ _ → Empty.isProp⊥)
        (isProp× (isPropΠ λ _ → Empty.isProp⊥) (isPropΠ λ _ → Empty.isProp⊥))))

  module At (t : T₁₂) where
    open EighteenTail.Over t using (f₁₀)
    abstract
      marks : Independent A 2 0 ν* last
      marks = T.rec2 prop (λ { (x , m , a) (v , nz , b) →
        subst (Independent A 2 0 ν*) b
          (EighteenBinary.Over.pair t ν*
            (T.map (λ { (u , live , d) → u , live , cong (fst P.binary) d ∙ a })
              (DoubledSigmaEvery.Nu.detect t x m)) v nz) })
        represents (Choice.on t last (snd (fst singleton)))

abstract
  unique : (t : T₁₂) (x : fst A) → Over.Tenth t x → x ≡ last
  unique t x m = Over.unique t x last m (Choice.on t last (snd (fst singleton)))

  independent : Independent A 2 0 ν* last
  independent = T.rec prop At.marks exists₁₂

private module W = Model.With A comm ν* last independent using (chart; first; second)

chart : GroupEquiv C A
chart = W.chart EighteenUpper.binary

abstract
  first : fst (fst chart) e ≡ ν*
  first = W.first

  second : fst (fst chart) h ≡ last
  second = W.second
