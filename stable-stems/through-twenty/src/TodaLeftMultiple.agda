{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaLeftMultiple where

-- For a suspended middle letter one can slide any natural multiple
-- of the first letter into the middle, working entirely with classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as V
import TodaSlide

module At {n m : ℕ} {A D : Pointed₀}
  (a f : S₊∙ (suc (suc n)) →∙ D) (g : S₊∙ (suc m) →∙ S₊∙ (suc n))
  (h : A →∙ S₊∙ (suc (suc m))) (k : ℕ) where
  private
    d = degree (suc n) k
    module R = V.SameLeftClass a (f ∘∙ d) (suspMap m g) h
    module L = TodaSlide.Left f d (suspMap m g) h

  abstract
    send : (b : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc n))) →
      ∣ a ∣₂ ≡ pos k ℤ[ π'Gr (suc n) D ]· ∣ f ∣₂ →
      pos k ℤ[ π'Gr (suc m) (S₊∙ (suc (suc n))) ]· ∣ suspMap m g ∣₂ ≡ ∣ b ∣₂ →
      (x : R.Source.Classes) → R.Source.Member x → Toda.Bracket.Member f b h x
    send b p q x t = L.middle b (target-degree g k ∙ q) x
      (R.member (p ∙ sym (source-degree (suc n) k f)) x t)
