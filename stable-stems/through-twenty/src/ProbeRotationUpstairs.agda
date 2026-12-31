{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationUpstairs where

-- Realize the normalization by a specified map U⁺ → M, with
-- the equations on U⁺ as well as a pointwise comparison on W.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeRotationDirections where
  -- Changes available before restriction to the comparison fibre.
  -- Each of the eight combinations is invisible to all four low rows.
  open IsGroupHom

  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import ProbeRotationColumns using (M; entry; value)
  open import BinaryCohomologyCorrection using (choose)
  import ProbeAdem

  module On (U : Pointed₀) (x v : U →∙ K 51)
    (low : SqRed⁺ 51 1 ∣ x ∣₂ ≡ 0ₕ∙ 52)
    (relation : SqRed⁺ 51 4 ∣ x ∣₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ v ∣₂)) where
    private
      module A = ProbeAdem.Rotation U using (closed; drops)
      module D = ProbeAdem.Third.Given U ∣ x ∣₂ ∣ v ∣₂ low relation using (first; second; two)
      module G = AbGroupStr (snd (H U 60))

    a = Sq⁺∙ 51 1 ∘∙ v
    b = Sq⁺∙ 51 2 ∘∙ x
    c = Sq⁺∙ 52 2 ∘∙ a

    private
      abstract
        triv : (n : ℕ) (f : U →∙ K n) (V : AbGroup ℓ-zero) (op : AbGroupHom (H U n) V) →
          fst op ∣ f ∣₂ ≡ AbGroupStr.0g (snd V) → (i : Bool) →
          fst op ∣ choose n i f ∣₂ ≡ AbGroupStr.0g (snd V)
        triv n f V op h false = pres1 (snd op)
        triv n f V op h true = h

    module At-bits (i j k : Bool) where
      u = choose 52 i a
      y = choose 53 j b
      z = choose 54 k c
      direction : U →∙ M
      fst direction t = fst u t , fst y t , fst z t
      snd direction s = snd u s , snd y s , snd z s

      abstract
        first : coHomFun∙ 53 direction (SqRed⁺ 52 1 ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53
        first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)
          ∙ triv 52 a (H U 53) (SqRed⁺Hom 52 1) (A.closed ∣ v ∣₂) i

        second : coHomFun∙ 55 direction (SqRed⁺ 53 2 ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55
        second = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
          ∙ triv 53 b (H U 55) (SqRed⁺Hom 53 2) D.two j

        third : coHomFun∙ 60 direction value ≡ 0ₕ∙ 60
        third = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)
          ∙ cong₂ G._+_
            (triv 53 b (H U 60) (compGroupHom (SqRed⁺Hom 53 1)
              (compGroupHom (SqRed⁺Hom 54 2) (SqRed⁺Hom 56 4))) D.first j)
            (cong₂ G._+_
              (triv 54 c (H U 60) (compGroupHom (SqRed⁺Hom 54 1) (SqRed⁺Hom 55 5)) (A.drops ∣ v ∣₂) k)
              (triv 53 b (H U 60) (SqRed⁺Hom 53 7) D.second j) ∙ G.+IdL _)
          ∙ G.+IdL _

open IsGroupHom

open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import ProbeRotationColumns using (M; entry)
open import BinaryCohomologyCorrection using (choose)
open import TowerProbe using (x; v)
open import TowerProbeEquations using (module C)
open import PointwiseProbeNull using (module P)
open import ChosenProbe using (c; reads; to-G)
open import ProbeComparisonEntries using (α; ν)
open import ProbeWideMark using (W; character; to-U; π; kills)

import ProbeRotationAdjustment
import ProbeRotationNormalization
import ProbeRotationAction
import ProbeIntegralEquation
import ProbeRestriction
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open P using (U⁺; project)

private
  module A = AbGroupStr (snd (H U⁺ 55))
  module F = Exact.Functor ℤ/2 55 using (compose)
  X = x ∘∙ project
  V = v ∘∙ project
  ε = SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ V ∣₂)
  τ = SqRed⁺ 51 4 ∣ X ∣₂
  abstract
    low : SqRed⁺ 51 1 ∣ X ∣₂ ≡ 0ₕ∙ 52
    low = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)
      ∙ cong (coHomFun∙ 52 project) ProbeIntegralEquation.first ∙ pres1 (snd (coHomHom∙ 52 project))

    total : ε A.+ τ ≡ A.0g
    total = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
      ∙ sym (F.compose P.d to-G C.h)
      ∙ cong (coHomFun∙ 55 P.d) (ProbeRestriction.On.low c reads)
      ∙ pres1 (snd (coHomHom∙ 55 P.d))

    relation : τ ≡ ε
    relation = sym (A.+IdL _) ∙ cong (A._+ τ) (sym (At.red-two U⁺ 55 ε))
      ∙ sym (A.+Assoc _ _ _) ∙ cong (ε A.+_) total ∙ A.+IdR _

  module E = ProbeRotationDirections.On U⁺ X V low relation using (module At-bits; a; b; c)
  module R = ProbeRotationAdjustment.Over W character kills using (t₂; t₃; t₄)

  abstract
    specialize : (n : ℕ) (g : W →∙ K n) (h : U⁺ →∙ K n) →
      ((x : typ W) → fst g x ≡ fst h (fst to-U x)) → (i : Bool) → (x : typ W) →
      fst (choose n i g) x ≡ fst (choose n i h) (fst to-U x)
    specialize n g h e false x = refl
    specialize n g h e true x = e x

module On (u : W →∙ M) where
  private
    i = fst R.t₂ ∣ entry 2 ∘∙ u ∣₂
    j = fst R.t₃ ∣ entry 3 ∘∙ u ∣₂
    k = fst R.t₄ ∣ entry 4 ∘∙ u ∣₂
    a = Sq⁺∙ 51 1 ∘∙ (ν ∘∙ π)
    b = Sq⁺∙ 51 2 ∘∙ (α ∘∙ π)
    d = Sq⁺∙ 52 2 ∘∙ a
  open E.At-bits i j k public using (direction; first; second; third)
  open ProbeRotationNormalization.On u public using (adjusted; vanishes)
  abstract
    along : (t : typ W) → fst adjusted t ≡ ProbeRotationAction.sum (fst u t) (fst direction (fst to-U t))
    along t = cong (ProbeRotationAction.sum (fst u t)) λ r →
      specialize 52 a E.a (λ _ → refl) i t r , specialize 53 b E.b (λ _ → refl) j t r ,
      specialize 54 d E.c (λ _ → refl) k t r
