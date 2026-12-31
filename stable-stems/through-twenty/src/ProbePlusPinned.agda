{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbePlusPinned where

-- Fix the integral coordinate before the low normalization. It is
-- pulled back from U and its representative depends only on c and e.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbePinnedEntry where
  -- The integral input is fixed before lifting the ten coordinates.
  -- Replacing just that entry keeps the nine other nullities.
  open IsGroupHom

  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (P; coordinates; module On; module I)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)

  module Over (U X : Pointed₀) (o : Observations X (coordinates P3)) (j : U →∙ X) where
    module C = On false X o using (B; adjusted; m; next; p; projection; q; third)
    n = ∣ C.third ∘∙ j ∣₂
    Input = Σ[ z ∈ (U →∙ I.Z) ] ∣ I.s ∘∙ z ∣₂ ≡ n
    Raw = Σ[ g ∈ (U →∙ C.next) ] C.p ∘∙ (C.projection ∘∙ g) ≡ j

    module At-input (z : Input) where
      b : U →∙ C.B
      b = (λ y → fst j y , fst (fst z) y) , λ i → snd j i , snd (fst z) i
      module R = Coordinates {L = coordinates P} C.adjusted b using (CoordinateZero; merely-lift)
      Lifted = Σ[ g ∈ (U →∙ C.next) ] C.projection ∘∙ g ≡ b

      abstract
        left : C.p ∘∙ b ≡ j
        left = ΣPathP (refl , sym (rUnit (snd j)))

        right : C.q ∘∙ b ≡ fst z
        right = ΣPathP (refl , sym (rUnit (snd (fst z))))

      private
        abstract
          after : (d : ℕ) (u : X →∙ K d) (g : U →∙ C.next) (p : C.p ∘∙ (C.projection ∘∙ g) ≡ j) →
            ((x : typ U) → fst u (fst (C.p ∘∙ (C.projection ∘∙ g)) x) ≡ pt (K d)) →
            ∣ (u ∘∙ C.p) ∘∙ b ∣₂ ≡ 0ₕ∙ d
          after d u g p h = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d)
            (funExt λ x → cong (fst u) (λ i → fst (p (~ i)) x) ∙ h x))

          middle : ∣ C.adjusted (5 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 63
          middle = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
            ∙ cong₂ (AbGroupStr._+_ (snd (H U 63))) refl (snd z) ∙ At.red-two U 63 n

          all : Raw → R.CoordinateZero
          all (g , p) (0 , _) = after 46 (o (0 , tt)) g p (λ x k → snd (fst g x) k (0 , tt))
          all (g , p) (1 , _) = after 49 (o (1 , tt)) g p (λ x k → snd (fst g x) k (1 , tt))
          all (g , p) (2 , _) = after 53 (o (2 , tt)) g p (λ x k → snd (fst g x) k (2 , tt))
          all (g , p) (3 , _) = after 54 (o (3 , tt)) g p (λ x k → snd (fst g x) k (3 , tt))
          all (g , p) (4 , _) = after 55 (o (4 , tt)) g p (λ x k → snd (fst g x) k (4 , tt))
          all _ (5 , _) = middle
          all (g , p) (6 , _) = after 61 (o (6 , tt)) g p (λ x k → snd (fst g x) k (6 , tt))
          all (g , p) (7 , _) = after 63 (o (7 , tt)) g p (λ x k → snd (fst g x) k (7 , tt))
          all (g , p) (8 , _) = after 64 (o (8 , tt)) g p (λ x k → snd (fst g x) k (8 , tt))
          all (g , p) (9 , _) = after 64 (Sq⁺∙ 60 4 ∘∙ C.m) g p (λ x k → snd (fst g x) k (9 , tt))

      abstract
        obtain : T.∥ Raw ∥₁ → T.∥ Lifted ∥₁
        obtain = T.rec T.squash₁ (λ v → R.merely-lift (all v))

import Cubical.HITs.SetTruncation as ST
open IsGroupHom

open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
open import ProbePlus using (module Top)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
import HopfInvariantOne.Geometry.CofiberCohomologyExact
import ProbePlus

import ProbeIntegralOnFibre
import ProbeRestriction
import ProbeIntegralCorrection

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlus.On c e public using (U; U⁺; d; project; to-G)
  module Section = ProbeIntegralCorrection.Over c e using (represent)
  module F = ProbeRestriction.On c e using (M; top)
  n = coHomFun∙ 63 to-G C.a
  private
    abstract
      closed : SqRed⁺ 63 1 n ≡ 0ₕ∙ 64
      closed = T.rec (ST.squash₂ _ _) (λ { (z , p) → cong (SqRed⁺ 63 1) (sym (p ∙ F.top))
        ∙ sym (SqRed⁺-natural 63 1 z ∣ Top.s ∣₂)
        ∙ cong (coHomFun∙ 64 z) (Top.gap (Sq⁺∙ 63 1 ∘∙ Top.s))
        ∙ pres1 (snd (coHomHom∙ 64 z)) }) (ProbeIntegralOnFibre.On.exists c e)

  s₀ : U →∙ Top.Z
  s₀ = fst (Section.represent n closed)
  s : U⁺ →∙ Top.Z
  s = s₀ ∘∙ d

  abstract
    reads : ∣ Top.s ∘∙ s ∣₂ ≡ coHomFun∙ 63 project C.a
    reads = cong ∣_∣₂ (sym (∘∙-assoc Top.s s₀ d))
      ∙ cong (coHomFun∙ 63 d) (snd (Section.represent n closed))
      ∙ HopfInvariantOne.Geometry.CofiberCohomologyExact.Functor.compose ℤ/2 63 d to-G C.a

  module At-map (X : Pointed₀) (o : Observations X (coordinates P3)) (j : U⁺ →∙ X) where
    module A = ProbePinnedEntry.Over U⁺ X o j
    module Given (top : A.n ≡ coHomFun∙ 63 project C.a) where
      open A.At-input (s , reads ∙ sym top) public using (b; Lifted; obtain; left; right)
