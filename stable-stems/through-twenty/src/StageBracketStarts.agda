{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StageBracketStarts where

-- Slide the double past the inner suspended map to compare the
-- product with the specified attaching track.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import DoubledCone using (module LevelAt)
import SuspensionDoubling

module At {d n : ℕ} {Y : Pointed₀}
  (s : S₊∙ (suc (suc d)) →∙ Y) (u : S₊∙ (suc n) →∙ S₊∙ (suc d)) where
  f = s ∘∙ LevelAt.two d
  g = suspMap n u
  private
    abstract
      slide : LevelAt.two d ∘∙ g ≡ g ∘∙ LevelAt.two n
      slide = SuspensionDoubling.At.Along.action (S₊∙ (suc d)) n u
        ∙ sym (LevelAt.double n g)

  abstract
    move : f ∘∙ g ≡ ∙Π (s ∘∙ g) (s ∘∙ g)
    move = ∘∙-assoc s (LevelAt.two d) g ∙ cong (s ∘∙_) slide
      ∙ sym (∘∙-assoc s g (LevelAt.two n)) ∙ LevelAt.double n (s ∘∙ g)

    against : (v : S₊∙ (suc (suc n)) →∙ Y) →
      ST.∥ ∙Π (s ∘∙ g) (s ∘∙ g) ≡ v ∥₂ → ST.∥ f ∘∙ g ≡ v ∥₂
    against v = ST.map (move ∙_)
