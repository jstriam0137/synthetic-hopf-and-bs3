{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PointedResidualContract where

-- A degree-60 observation on a 61-connected space is determined
-- on spheres. If it vanishes on the kernel of a projection and
-- the latter factors through a 62-connected space, its normalized
-- pointwise contraction is unique. No point of the source is chosen.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited; sphere)
open import ProbeSphereReduction using (S; Z; point)
import BottomSphereRead

module Over {D E : Pointed₀} (r : E →∙ D) (f : E →∙ Z)
  (cD : isConnected 3 (typ D)) (cE : isConnected 2 (typ E))
  (test : (g : S →∙ E) → ∣ r ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ f ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂)
  {A Y : Type} (a : Y → A) (cA : isConnected 62 A) (cY : isConnected 61 Y)
  (k : A → typ D) (g : Y → typ E) (e : (y : Y) → fst r (g y) ≡ k (a y))
  (s : Y) where
  private
    P : Pointed₀
    P = Y , s
    h : Y → typ Z
    h y = fst f (g y)

    abstract
      vanishes : (u : g s ≡ pt E) (j : S →∙ P) →
        ∣ r ∘∙ ((g , u) ∘∙ j) ∣₂ ≡ ∣ const∙ _ _ ∣₂
      vanishes u j = T.rec (squash₂ _ _) (λ t →
        point cD _ (const∙ _ _) (funExt λ y →
          e (fst j y) ∙ cong k (t y) ∙ sym (e s) ∙ cong (fst r) u ∙ snd r))
        (sphere 60 (λ y → a (fst j y) ≡ a s) (λ _ → isConnectedPath 61 cA _ _))

      bottom : (u : g s ≡ pt E) (y : Y) → h y ≡ pt Z
      bottom u y = cong (λ z → fst z y)
        (BottomSphereRead.detect 59 cY (isHomogeneousEM {G = ℤ/2} 60) (hLevelEM ℤ/2 60)
          (f ∘∙ (g , u)) (λ j → cong ∣_∣₂ (∘∙-assoc f (g , u) j)
            ∙ test ((g , u) ∘∙ j) (vanishes u j)))

    Normal : (Y → typ Z) → Type
    Normal b = Path (P →∙ (typ Z , b s)) (b , refl) (const∙ _ _)

  Contraction = Normal h
  abstract
    unique : isProp Contraction
    unique = isConnected→∙ {A = P} {B = typ Z , h s} 61 1 cY (hLevelEM ℤ/2 60)
      (h , refl) (const∙ _ _)

    canonical : Contraction
    canonical = T.rec unique (λ u → transport (λ i → Normal (λ y → bottom u y (~ i))) refl)
      (inhabited (isConnectedPath 1 cE _ _))

  contract : (y : Y) → h y ≡ h s
  contract y = cong (λ z → fst z y) canonical
