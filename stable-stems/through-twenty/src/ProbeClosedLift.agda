{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeClosedLift where

-- A closed degree-63 class admits a closed lift to the product. An
-- arbitrary lift has Bockstein pulled back from the equations. Its
-- restrictions to the two detecting axes force that class of the
-- equations to be a Bockstein as well.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)

private module StableClosedRepresentative where
  -- A closed degree-63 class admits a closed liftClosed to the product. An
  -- arbitrary liftClosed has Bockstein pulled back from the equations. Its
  -- restrictions to the two detecting axes force that class of the
  -- equations to be a Bockstein as well.
  open IsGroupHom

  open import Cubical.Data.Sigma using (Σ-syntax)

  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

  private
    liftClosed : {X Y E D B : Type} (q : X → Y) (δ : X → D) (d : Y → E)
        (g : D → E) (r : B → D) (u : D) (v : E)
        (sq : (x : X) → g (δ x) ≡ d (q x))
        (s : (z : D) → g z ≡ v → T.∥ Σ[ y ∈ B ] r y ≡ z ∥₁)
        (t : (y : Y) → T.∥ Σ[ x ∈ X ] q x ≡ y ∥₁)
        (fix : X → B → X)
        (stays : (x : X) (w : B) → q (fix x w) ≡ q x)
        (clear : (w : B) (x : X) → r w ≡ δ x → δ (fix x w) ≡ u) →
        (y : Y) → d y ≡ v → T.∥ Σ[ x ∈ X ] (q x ≡ y) × (δ x ≡ u) ∥₁
    liftClosed q δ d g r u v sq s t fix stays clear y e =
      T.rec T.squash₁ (λ { (x , p) → T.map
        (λ { (w , a) → fix x w , (stays x w ∙ p) , clear w x a })
        (s (δ x) (sq x ∙ cong d p ∙ e)) }) (t y)

  module On {U U₀ target : Pointed₀} (p₀ : U →∙ U₀) (f : U₀ →∙ target)
      (null : (a : typ U) → fst f (fst p₀ a) ≡ pt target)
      (down : fst (H target 64) → fst (H target 63))
      (exact : (y : fst (H target 64)) (z : fst (H U₀ 63)) →
        coHomFun∙ {G = ℤ/2} 64 f y ≡ SqRed⁺ 63 1 z → SqRed⁺ 63 1 (down y) ≡ y)
      (pull63 : isSurjective (coHomHom∙ {G = ℤ/2} 63 p₀))
      (at64 : (x : fst (H U₀ 64)) → coHomFun∙ {G = ℤ/2} 64 p₀ x ≡ 0ₕ∙ 64 →
        T.∥ Σ[ y ∈ fst (H target 64) ] coHomFun∙ {G = ℤ/2} 64 f y ≡ x ∥₁)
      (at63 : (x : fst (H U₀ 63)) → coHomFun∙ {G = ℤ/2} 63 p₀ x ≡ 0ₕ∙ 63 →
        T.∥ Σ[ y ∈ fst (H target 63) ] coHomFun∙ {G = ℤ/2} 63 f y ≡ x ∥₁)
      (mono : isInjective (coHomHom∙ {G = ℤ/2} 64 f))
      (mono′ : isInjective (SqRed⁺Hom {A = target} 63 1)) where
    private
      module N = Functor ℤ/2 64
      module M = Functor ℤ/2 63 using (compose; constant; homotopy)
      module B = AbGroupStr (snd (H U₀ 63))
      module E = AbGroupStr (snd (H U₀ 64))
      module F = AbGroupStr (snd (H U 63))

      abstract
        fixed : (z : fst (H U₀ 63)) (w : fst (H target 63)) →
          coHomFun∙ {G = ℤ/2} 63 p₀ (z B.+ coHomFun∙ {G = ℤ/2} 63 f w) ≡ coHomFun∙ {G = ℤ/2} 63 p₀ z
        fixed z w = pres· (snd (coHomHom∙ {G = ℤ/2} 63 p₀)) z (coHomFun∙ {G = ℤ/2} 63 f w)
          ∙ cong (coHomFun∙ {G = ℤ/2} 63 p₀ z F.+_) (M.compose p₀ f w
            ∙ M.homotopy (f ∘∙ p₀) (const∙ U target) null w ∙ M.constant U target w)
          ∙ F.+IdR _

        corrected : (y : fst (H target 64)) (z : fst (H U₀ 63)) →
          coHomFun∙ {G = ℤ/2} 64 f y ≡ SqRed⁺ 63 1 z →
          SqRed⁺ 63 1 (z B.+ coHomFun∙ {G = ℤ/2} 63 f (down y)) ≡ 0ₕ∙ 64
        corrected y z t = pres· (snd (SqRed⁺Hom {A = U₀} 63 1)) z (coHomFun∙ {G = ℤ/2} 63 f (down y))
          ∙ cong (SqRed⁺ 63 1 z E.+_) (sym (SqRed⁺-natural 63 1 f (down y))
            ∙ cong (coHomFun∙ {G = ℤ/2} 64 f) (exact y z t) ∙ t)
          ∙ At.red-two U₀ 64 (SqRed⁺ 63 1 z)

    abstract
      closed : (x : fst (H U 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 →
        T.∥ Σ[ z ∈ fst (H U₀ 63) ] (coHomFun∙ 63 p₀ z ≡ x) × (SqRed⁺ 63 1 z ≡ 0ₕ∙ 64) ∥₁
      closed = liftClosed (coHomFun∙ 63 p₀) (SqRed⁺ 63 1) (SqRed⁺ 63 1)
        (coHomFun∙ 64 p₀) (coHomFun∙ 64 f) (0ₕ∙ 64) (0ₕ∙ 64)
        (SqRed⁺-natural 63 1 p₀) at64 pull63
        (λ x y → x B.+ coHomFun∙ 63 f (down y)) (λ x y → fixed x (down y)) corrected

      kernel : (z : fst (H U₀ 63)) → coHomFun∙ {G = ℤ/2} 63 p₀ z ≡ 0ₕ∙ 63 →
        SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 → z ≡ 0ₕ∙ 63
      kernel z t q = T.rec (B.is-set _ _) (λ { (v , r) → sym r
        ∙ cong (coHomFun∙ {G = ℤ/2} 63 f) (mono′ v
          (mono (SqRed⁺ 63 1 v) (SqRed⁺-natural 63 1 f v ∙ cong (SqRed⁺ 63 1) r ∙ q)))
        ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 63 f)) }) (at63 z t)

open IsGroupHom

open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import TowerProbeEquations using (target; module I; module C; module From)
open import TowerProbe using (G; ir; iv)
open import TowerProbeFibres using (U₀; j)
open import TowerProbeFibreReadings using (injective64)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import ProbeHighRestriction using (iᵥ; iᵣ)
import ProbeHighRestriction
import ProbeFibreBockstein
import SingleEMBasis

import ProbeExactTarget
import ProbeTargetSpan as Span

module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  module A = ProbeHighRestriction.Over c e using (module A; module N; pull63; injective)
  open From c
  module D = ProbeExactTarget.Test64 c e (SingleEMBasis.Window.extend 47 16 (31 , refl))
    (SingleEMBasis.Window.extend 50 13 (37 , refl)) Span.span64 using (down; exact; injective)
  private
    module N = Functor ℤ/2 64

    abstract
      exact : (y : fst (H target 64)) (z : fst (H U₀ 63)) →
        coHomFun∙ 64 f y ≡ SqRed⁺ 63 1 z → SqRed⁺ 63 1 (D.down y) ≡ y
      exact y z t = T.rec (AbGroupStr.is-set (snd (H target 64)) _ _)
        (λ { (b , s) → D.exact (SingleEMBasis.Window.generate 47 15 (32 , refl))
          (SingleEMBasis.Window.generate 50 12 (38 , refl)) y (coHomFun∙ 63 iᵣ z) b r
          (isInjective→isMono (coHomHom∙ 64 j) injective64
            (v ∙ cong (SqRed⁺ 63 1) (sym s) ∙ sym (SqRed⁺-natural 63 1 j b))) })
        (ProbeFibreBockstein.antecedent (SingleEMBasis.Window.generate 61 2 (59 , refl))
          (SingleEMBasis.Window.extend 61 3 (58 , refl)) (coHomFun∙ 63 iᵥ z)
          (coHomFun∙ 64 (equations ∘∙ iv) y) (sym v))
        where
        r : coHomFun∙ 64 (equations ∘∙ ir) y ≡ SqRed⁺ 63 1 (coHomFun∙ 63 iᵣ z)
        r = N.homotopy (equations ∘∙ ir) (f ∘∙ iᵣ) (λ _ → refl) y
          ∙ sym (N.compose iᵣ f y) ∙ cong (coHomFun∙ 64 iᵣ) t ∙ SqRed⁺-natural 63 1 iᵣ z
        v : coHomFun∙ 64 j (coHomFun∙ 64 (equations ∘∙ iv) y) ≡ SqRed⁺ 63 1 (coHomFun∙ 63 iᵥ z)
        v = N.compose j (equations ∘∙ iv) y
          ∙ N.homotopy ((equations ∘∙ iv) ∘∙ j) (f ∘∙ iᵥ) (λ _ → refl) y
          ∙ sym (N.compose iᵥ f y) ∙ cong (coHomFun∙ 64 iᵥ) t ∙ SqRed⁺-natural 63 1 iᵥ z

  open StableClosedRepresentative.On p₀ f (λ z → snd z) D.down exact
    A.pull63 (A.A.Range.from-target 64 (17 , refl)) A.N.from-target A.injective
    (D.injective Span.span63) public using (closed; kernel)
