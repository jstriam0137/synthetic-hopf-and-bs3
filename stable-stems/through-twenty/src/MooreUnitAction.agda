{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnitAction where

-- A single low-dimensional Moore class governs the doubling of all
-- maps out of its suspensions, with arbitrary loop-space target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import LowMooreAdjoint using (S; s; up; down; cancel; natural)
open import SuspendedClasses using (up∙) renaming (S to susp)
open import LoopSquare using (module On)
open import LoopSquareNatural using (unit; after; lower-double; loop-ext)
open import MooreUnitPair
open ST using (∣_∣₂)

private
  module OnMap {Y : Pointed₀} (f : M →∙ Ω Y) where
    g = Ω→ (up f)
    abstract
      represents : g ∘∙ u ≡ f
      represents = sym (unit (up f)) ∙ Iso.ret ΩSuspAdjointIso f

      twice : On.square Y ∘∙ f ≡ g ∘∙ doubled
      twice = cong (On.square Y ∘∙_) (sym represents)
        ∙ sym (∘∙-assoc (On.square Y) g u)
        ∙ cong (_∘∙ u) (sym (after (up f))) ∙ ∘∙-assoc g (On.square (S M)) u

abstract
  null : Null → {Y : Pointed₀} (f : M →∙ Ω Y) →
    ∣ On.square Y ∘∙ f ∣₂ ≡ ∣ const∙ _ _ ∣₂
  null e f = cong ∣_∣₂ (OnMap.twice f) ∙ cong (ST.map (OnMap.g f ∘∙_)) e
    ∙ cong ∣_∣₂ (loop-ext (λ _ → snd (OnMap.g f)))

  shifted : Shift → (k : ℕ) {Y : Pointed₀} (f : susp k M →∙ Ω Y) →
    ∣ On.square Y ∘∙ f ∣₂ ≡ ∣ f ∘∙ up∙ k switch ∣₂
  shifted e zero f = cong ∣_∣₂ (OnMap.twice f) ∙ cong (ST.map (OnMap.g f ∘∙_)) e
    ∙ cong ∣_∣₂ (sym (∘∙-assoc (OnMap.g f) u switch) ∙ cong (_∘∙ switch) (OnMap.represents f))
  shifted e (suc k) {Y} f = cong ∣_∣₂ (sym (cancel (On.square Y ∘∙ f))
      ∙ cong up (lower-double f))
    ∙ cong (ST.map up) (shifted e k (down f))
    ∙ cong ∣_∣₂ (natural (down f) (up∙ k switch) ∙ cong (_∘∙ s (up∙ k switch)) (cancel f))
