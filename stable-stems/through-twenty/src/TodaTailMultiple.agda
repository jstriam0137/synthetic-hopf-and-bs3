{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaTailMultiple where

-- Changing the last input by precomposition with a degree map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; suspended-source-degree)
open import HopfLiftDesuspension using (suspend-composite-at)
import HigherStems.TodaNaturality as Natural
import TodaCoset

module On {m n : ℕ} {C D : Pointed₀} (f : C →∙ D) (g : S₊∙ (suc n) →∙ C)
  (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) (k : ℕ) where
  module A = TodaCoset.For f g h
  module Q = TodaCoset.For f g (h ∘∙ degree m k)
  module Take = Natural.Pre f g h (degree m k)

  abstract
    pre : (a : fst Q.L) → fst Q.pre a ≡ pos k ℤ[ Q.G ]· fst A.pre a
    pre = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (cong (u ∘∙_) (suspend-composite-at m m h (degree m k))
        ∙ sym (∘∙-assoc u (suspMap m h) (suspMap m (degree m k))))
      ∙ suspended-source-degree m k (u ∘∙ suspMap m h)

    scale : (x : fst Q.G) → Take.class-map x ≡ pos k ℤ[ Q.G ]· x
    scale = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree m k)
