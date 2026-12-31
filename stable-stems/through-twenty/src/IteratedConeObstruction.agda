{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IteratedConeObstruction where

-- A square on the looped cofiber can obstruct any number of
-- desuspensions, independently of the chosen representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.HITs.Pushout using (cofib∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
import Cubical.Homotopy.Group.SuspensionMap
import HopfInvariantOne.Geometry.SuspensionCofiber as Suspension
open import SuspendedClasses using (normalize)
open import SuspensionComposition using (S; raise; iterate)
open import IteratedCounit using (Σ⁺)
open import IteratedSquareTest using (module Test)
open ST using (∣_∣₂)

abstract
  cone : (m d k : ℕ) (f : S m →∙ S d) →
    cofib∙ (fst (raise m d k f)) ≡ Σ⁺ k (cofib∙ (fst f))
  cone m d zero f = refl
  cone m d (suc k) f = cong (λ u → cofib∙ (fst u)) (sym (normalize (k + m) g))
    ∙ ua∙ (fst D.equivalence) (snd D.equivalence)
    ∙ cong (λ A → Susp∙ (typ A)) (cone m d k f)
    where
    g : S (k + m) →∙ S (k + d)
    g = raise m d k f
    module D = Suspension.Construction (fst g)

  represents : (m d k : ℕ) (f : S m →∙ S d) →
    fst (iterate m d k) ∣ f ∣₂ ≡ ∣ raise m d k f ∣₂
  represents m d zero f = refl
  represents m d (suc k) f = cong (fst (Cubical.Homotopy.Group.SuspensionMap.suspMapπ'Hom (k + m)))
    (represents m d k f)

module At (m d k n i : ℕ) (w : S (k + m) →∙ S (k + d)) where
  module Q = Test k n i
  abstract
    blocked : T.∥ Q.Condition (cofib∙ (fst w)) ∥₁ →
      (x : π' (suc m) (S d)) → fst (iterate m d k) x ≡ ∣ w ∣₂ → ⊥
    blocked test = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isProp⊥)) λ f p →
      T.rec2 isProp⊥ (λ q h → Q.At.impossible (cofib∙ (fst f))
        (subst Q.Condition (cong (λ u → cofib∙ (fst u)) q ∙ cone m d k f) h))
        (Iso.fun ST.PathIdTrunc₀Iso (sym p ∙ represents m d k f)) test
