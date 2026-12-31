{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarChosenSixteen where

-- The James-stage class gives a specified order-eight lift of ν*.
-- Its odd H₁₆ reading distinguishes it from lifts starting on S¹⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import DyadicPowers using (module Op)
open import CyclicDyadicPair using (Independent)
open import NuStarPrimary using (A)
open import EighteenUpperColumns using (A₁₆; A₁₇; E₁₆)
open import EighteenUpperParity using (h; module L)
open import NuStarStageParity using (module J; read)
open import NuStarStageReading using (bracket; sigma)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import NuStarStageValue using (module With; module Pair)
open import EighteenSixteenSection using (module Ingredients; project; c)
open Ingredients using (by; a; b; module X)
import NuStarPrecursor as Low
import NuStarPrecursorPeriod as Order
import EighteenEtaReading as Eta
import EighteenSixteenSection as LowSection
import EighteenUpperSection as HighSection
open ST using (∣_∣₂)
open IsGroupHom

private
  module Q = GroupStr (snd J.V)
  C = L.L.group
  clear = Torsion.scale A₁₆ c 9
  abstract
    kill : (u : S₊∙ 34 →∙ S₊∙ 23) →
      isInKer by (Op.twice A₁₆ (fst Low.post ∣ u ∣₂))
    kill u = sym (multiply A₁₆ x 3 189) ∙ multiply A₁₆ x 9 63
      ∙ cong (fst clear) (Order.sigma ∣ u ∣₂) ∙ pres1 (snd clear)
      where
      x : fst A₁₆
      x = Op.twice A₁₆ (fst Low.post ∣ u ∣₂)

    against : (u : S₊∙ 34 →∙ S₊∙ 23) →
      isInKer by (Op.twice A₁₆ ∣ σ 7 ∘∙ u ∣₂)
    against u = cong (λ z → fst by (Op.twice A₁₆ ∣ z ∘∙ u ∣₂)) (sigma 7) ∙ kill u

    two : (x : fst C) → Period 2 C x
    two x = kerGroup≡ L.L.scale (snd x)

    odd-scale : (x : fst A₁₆) → fst h (fst by x) ≡ fst h x
    odd-scale x = homPresℤ· h (fst a x) (pos 3)
      ∙ cong (pos 3 ℤ[ C ]·_) (homPresℤ· h x (pos 189))
      ∙ sym (multiply C (fst h x) 3 189)
      ∙ sym (L.V.·IdR _)
      ∙ snd (inverse 2 567 1 283 refl) C (fst h x) (two (fst h x))

    neg : (x : fst A₁₆) → X.inv (fst by (X.inv x)) ≡ fst by x
    neg x = cong X.inv (presinv (snd by) x) ∙ GroupTheory.invInv A₁₆ _

  module V = With by against
  independent : (x : fst A) → isProp (Independent A 2 0 x Eta.axis)
  independent x = isProp× (Op.is-set A _ _) (isProp× (Op.is-set A _ _)
    (isProp× (isPropΠ λ _ → Empty.isProp⊥)
      (isProp× (isPropΠ λ _ → Empty.isProp⊥) (isPropΠ λ _ → Empty.isProp⊥))))

generator : fst A₁₆
generator = V.selected

private
  abstract
    represents : T.∥ Σ[ x ∈ fst A₁₆ ] Low.InBracket x × (X.inv (fst by x) ≡ generator) ∥₁
    represents = T.map (λ { (x , m , q) → X.inv (fst read x) , bracket x m ,
      neg (fst read x) ∙ q }) V.represents

abstract
  eight : Period 8 A₁₆ generator
  eight = T.rec (X.is-set _ _) (λ { (x , m , q) →
    subst (Period 8 A₁₆) q (Ingredients.eight x m) }) represents

  pair : Independent A 2 0 (fst project generator) Eta.axis
  pair = T.rec (independent _) (λ { (x , m , q) →
    subst (λ u → Independent A 2 0 (fst project u) Eta.axis) q
      (Ingredients.detects x m) }) represents

  odd : ¬ isInKer h generator
  odd z = T.rec Empty.isProp⊥ (λ { (x , m , q) → Pair.detects x m
    (cong (fst h) (presinv (snd read) x) ∙ presinv (snd h) (fst read x)
      ∙ cong L.V.inv (sym (odd-scale (fst read x)) ∙ cong (fst h) q ∙ z)
      ∙ GroupTheory.inv1g C) }) V.represents

section : LowSection.Section
section = LowSection.Pair.section generator eight pair

upper : HighSection.Section
upper = compGroupHom (fst section) E₁₆ , snd section
