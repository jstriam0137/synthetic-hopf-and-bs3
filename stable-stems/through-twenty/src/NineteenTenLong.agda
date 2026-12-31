{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenTenLong where

-- The left entry of ⟨4ρ₂,8,3ν⟩ has period eight on S¹¹.
-- Use the section of E² from the fifteenth stem to keep the
-- same period one sphere lower.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import SuspensionComposition using (S; iterate; raise; module Degree)
open import JoinInterchange using (normalize-many)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import BinaryTowerLES using (module SphereDouble)
open import DyadicPowers using (dyadic; natural)
open import CyclicDyadic using (module Powers)
open import FifteenNineDescent using (E₉; B₁₀)
open import FifteenMiddle using (module Split)
open import MuSeventeen using (module Last)
open import RhoNuBracket using (module Entry; module Choice)
open Entry using (d; eight; τ; β)
import HigherStems.Toda as Toda
import IndexedSuspensions as I
open import SuspensionThrough using (split)
import NineteenElevenEntries as Lower
import StableIterate
import StableTodaLift
import TodaCongruence as C
import TodaImageLift
open TodaImageLift.Classes using (on-map; zero-below; realize)
open ST using (∣_∣₂)

up = iterate 28 9 36
private
  b = degree 24 8
  σ = compGroupHom Split.section E₉
  u = fst Lower.rho-down
  ρ = fst σ u
  U = π'Gr 60 (S 60)
  i = idfun∙ (S 60)
  module A = GroupStr (snd U)

  abstract
    e : fst (iterate 24 9 36) ρ ≡ τ
    e = I.Classes.unpack 60 45 _ _ (split 24 9 1 35 ρ)
      ∙ cong (fst (iterate 25 10 35)) (Split.lifts u) ∙ snd Lower.rho-down

    period : dyadic B₁₀ 3 ρ ≡ 1π' 25
    period = sym (natural σ 3 u)
      ∙ cong (fst σ) (Lower.mono _ (natural (iterate 25 10 35) 3 u
        ∙ cong (dyadic Last.X 3) (snd Lower.rho-down) ∙ Last.period))
      ∙ IsGroupHom.pres1 (snd σ)

    high : ∣ eight ∣₂ ≡ pos 8 ℤ[ U ]· ∣ i ∣₂
    high = cong ∣_∣₂ (SphereDouble.double 59 d)
      ∙ cong₂ A._·_ link link ∙ sym (Powers.read U 3 ∣ i ∣₂)
      where
      link : ∣ d ∣₂ ≡ dyadic U 2 ∣ i ∣₂
      link = sym (pinchMultiple-class 60 4 i) ∙ Powers.read U 2 ∣ i ∣₂

    mark : ∣ raise 24 24 36 b ∣₂ ≡ ∣ eight ∣₂
    mark = cong ∣_∣₂ (sym (normalize-many 24 24 36 b))
      ∙ Degree.preserves 24 36 b (pos 8) (sym (pinchMultiple-class 24 8 (idfun∙ (S 24))))
      ∙ sym high

    left : (f : S 24 →∙ S 9) → ∣ f ∣₂ ≡ ρ → ∣ f ∘∙ b ∣₂ ≡ 1π' 25
    left f p = source-degree 24 8 f ∙ Powers.read B₁₀ 3 ∣ f ∣₂ ∙ cong (dyadic B₁₀ 3) p ∙ period

    right : (h : S 27 →∙ S 24) → raise 27 24 36 h ≡ β → ∣ b ∘∙ h ∣₂ ≡ 1π' 28
    right h r = zero-below 27 24 24 36 b h (StableIterate.At.mono 27 24 20 refl 36)
      (cong ∣_∣₂ (cong (raise 24 24 36 b ∘∙_) r) ∙ cong (ST.map (_∘∙ β)) mark ∙ Entry.right)

    lift : (x : fst B₁₀) → x ≡ ρ → isInIm up Choice.ξ
    lift = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ f p →
      T.rec T.squash₁ (λ { (h , r) → T.map (λ { (v , t) → v , sym (Choice.computes (raise 24 9 36 f)
        (sym (on-map 24 9 36 f) ∙ cong (fst (iterate 24 9 36)) p ∙ e) (fst up v)
        (C.At.respects _ _ _ eight _ β refl mark (cong ∣_∣₂ r) _
          (StableTodaLift.Raise.even f b h 18 v t))) })
        (Toda.Bracket.from-null-classes f b h (left f p) (right h r)) })
        (realize 27 24 36 β (StableIterate.At.onto 27 24 20 refl 36 _))

abstract
  long : isInIm up Choice.ξ
  long = lift ρ refl
