{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedFiniteEMComparisonLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω^→)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; EMProduct; Observations)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
open EMCoordinates

up : EMCoordinates → EMCoordinates
count (up L) = count L
degree (up L) j = suc (degree L j)

raise-by : ℕ → EMCoordinates → EMCoordinates
count (raise-by r L) = count L
degree (raise-by r L) j = r + degree L j

private
  one : (L : EMCoordinates) → EMProduct L ≡ Ω (EMProduct (up L))
  one L = varying ∙ exchange
    where
    line : (j : Fin (count L)) → EM∙ ℤ/2 (degree L j) ≡ Ω (EM∙ ℤ/2 (suc (degree L j)))
    line = λ j → EM≃ΩEM+1∙ {G = ℤ/2} (degree L j)
    middle : Pointed₀
    middle = ((j : Fin (count L)) → typ (Ω (EM∙ ℤ/2 (suc (degree L j))))) , (λ j → refl)
    varying : EMProduct L ≡ middle
    varying i .fst = (j : Fin (count L)) → typ (line j i)
    varying i .snd j = pt (line j i)
    exchange : middle ≡ Ω (EMProduct (up L))
    exchange = ua∙ (isoToEquiv (iso (λ p i j → p j i) (λ p j i → p i j) (λ _ → refl) (λ _ → refl))) refl

looped-coordinates : (r : ℕ) (L : EMCoordinates) → EMProduct L ≡ (Ω^ r) (EMProduct (raise-by r L))
looped-coordinates zero L = refl
looped-coordinates (suc r) L = one L ∙ cong Ω (looped-coordinates r (up L)) ∙ cong (λ X → (Ω^ (suc r)) (EMProduct X)) interchange
  where
  interchange : raise-by r (up L) ≡ raise-by (suc r) L
  count (interchange i) = count L
  degree (interchange i) j = +-suc r (degree L j) i

module Step {S S' : Pointed₀} (p : S' →∙ S) (L : EMCoordinates)
  (kill : (j : Fin (count L)) (v : S →∙ EM∙ ℤ/2 (degree L j))
    → ST.∣ v ∘∙ p ∣₂ ≡ 0ₕ∙ (degree L j)) where
  private
    lift-to : Pointed₀ → Type₁
    lift-to P = {T : Pointed₀} (q : T →∙ P) (u : S →∙ T)
      → PT.∥ Σ[ f ∈ (S' →∙ fiber∙ q) ] Fiber.fiber-inclusion q ∘∙ f ≡ u ∘∙ p ∥₁
    coordinate-step : lift-to (EMProduct L)
    coordinate-step {T} q u = Lift.StageComparison.merely-comparison-step p obs u kill
      where
      obs : Observations T L
      obs j = (λ t → q .fst t j) , λ i → q .snd i j

  module Into {T P : Pointed₀} (r : ℕ) (q : T →∙ P) (u : S →∙ (Ω^ r) T) where
    private
      v = Ω^→ r q
      e = Fiber.loop-fiber-equivalence r q
      fwd = ≃∙map e
      back = ≃∙map (invEquiv∙ e)
      π = Fiber.fiber-inclusion v
      π' = Ω^→ r (Fiber.fiber-inclusion q)
      over : π' ∘∙ back ≡ π
      over = cong (_∘∙ back) (sym (Fiber.loop-fiber-projection r q))
        ∙ ∘∙-assoc π fwd back ∙ cong (π ∘∙_) (≃∙→ret/sec∙ e .snd) ∙ ∘∙-idˡ π
    abstract
      choose : EMProduct L ≡ (Ω^ r) P →
        PT.∥ Σ[ f ∈ (S' →∙ (Ω^ r) (fiber∙ q)) ] π' ∘∙ f ≡ u ∘∙ p ∥₁
      choose coordinates = PT.map
        (λ { (f , square) → back ∘∙ f , sym (∘∙-assoc π' back f) ∙ cong (_∘∙ f) over ∙ square })
        (subst lift-to coordinates coordinate-step v u)

  raised-step : {T : Pointed₀} (r : ℕ) (q : T →∙ EMProduct (raise-by r L)) (u : S →∙ (Ω^ r) T)
    → PT.∥ Σ[ f ∈ (S' →∙ (Ω^ r) (fiber∙ q)) ]
      Ω^→ r (Fiber.fiber-inclusion q) ∘∙ f ≡ u ∘∙ p ∥₁
  raised-step r q u = Into.choose r q u (looped-coordinates r L)
