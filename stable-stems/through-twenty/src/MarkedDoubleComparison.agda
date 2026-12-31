{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedDoubleComparison where

-- The marked octonionic lift fixes the degree-51 part of the comparison
-- used in the quaternionic construction.

open import Cubical.Foundations.Prelude

private module MarkedOctonionicLine where
  -- Mark the degree-51 line by the octonionic Hopf class.

  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import HopfReader

  private module MarkedSigmaNormalization where
    -- The octonionic Hopf class supplies a specified component on the second axis.

    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (Σ-syntax; _×_)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import StableProfiles
    open import StableTower
    open import StableAugmentation using (module Origin)
    import HopfRow
    import AdamsDoubleReadout as Read
    import StableTimeline
    import MarkedEighthTrack
    open ST using (∣_∣₂)

    module Over (t : T₁₂) where
      open StableTimeline.Over t using (module B₀; module B₁; module D₀; X₀; X₁; o₀; o₁; module R₁′; t₁)

      module J = MarkedEighthTrack.Along B₁.S.q using (module At; Test; adj; exists; independent)
      open J public using (Test; module At; adj; independent)

      module For (f : S₊∙ 53 →∙ S₊∙ 46) (detects : HopfReader.At.Detects 46 8 53 f) where
        private
          lifts = HopfRow.Step.AtMap.Given.lifts P0 44 X₀ o₀ (0 , tt) 8 8 (R1 3)
            f ∣ o₁ (3 , tt) ∣₂ (6 , refl) refl tt refl (R₁′.incidence (snd t₁) (3 , tt))

          abstract
            bottom : Read.At.Reads 44 (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
            bottom e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

        Marked = Σ[ v ∈ (S₊∙ 53 →∙ X₁) ] Test v × (B₀.S.projection ∘∙ v ≡ f)

        abstract
          exists : T.∥ Marked ∥₁
          exists = T.rec T.squash₁ (λ { (v , nz , e) →
            T.map (λ a → v , a , e ∙ ∘∙-idʳ f)
              (J.exists v (λ z → nz (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl) ∙ z))) })
            (lifts detects (idfun∙ X₀) bottom)

          unique : (a b : Marked) →
            ∣ At.null (fst a) (fst (snd a)) ∣₂ ≡ ∣ At.null (fst b) (fst (snd b)) ∣₂
          unique (v , a , p) (w , b , q) = independent v w a b
            (isInjective→isMono (B₀.proj 52) (D₀.vacant 52 tt) {x = ∣ v ∣₂} {y = ∣ w ∣₂} (cong ∣_∣₂ (p ∙ sym q)))

  open import Cubical.Foundations.Pointed using (_→∙_)
  open import StableTower using (T₁₂)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-suc)
  open import Cubical.HITs.Pushout using (cofib∙)
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness; suspend-attachment)
  import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Bottom
  open import MarkedAdjointBoundary using (suspend)
  import BS3OctonionicProjection as Oct
  import StemSeven.SqEight as Eight

  private

    f : (n : ℕ) → S₊∙ (suc (n + 14)) →∙ S₊∙ (suc (n + 7))
    f zero = Oct.projection
    f (suc n) = suspend (f n)

    bound : (n : ℕ) → 8 ≤ suc (n + 7)
    bound zero = ≤-refl
    bound (suc n) = ≤-suc (bound n)

    abstract
      witness : (n : ℕ) → Witness (cofib∙ (fst (f n))) (suc (n + 7)) 8 (bound n)
      witness zero = Eight.On.witness Oct.projection Oct.spherical
      witness (suc n) = suspend-attachment (fst (f n)) (suc (n + 7)) 8 (bound n) (bound (suc n)) (witness n)

  σ₄₆ : S₊∙ 53 →∙ S₊∙ 46
  σ₄₆ = f 38

  abstract
    detects : HopfReader.At.Detects 46 8 53 σ₄₆
    detects = Bottom.At.detects 44 52 8 (7 , refl) (bound 38) σ₄₆ (witness 38)

  module Over (t : T₁₂) where
    open MarkedSigmaNormalization.Over t public
    open For σ₄₆ detects public using (Marked; exists; unique)

private module MarkedProbeEntry where
  -- The comparison uses the unmodified second-stage differential R₂.
  -- Its two input columns are the marked integral degree 47 column
  -- and the unrestricted mod-two degree 51 column.

  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import MarkedProbeRows using (χ₀; v₀; b)
  open import MarkedHighNull using (B)
  open import StableProfiles using (P1; P2; R2)
  open import SteenrodChains using (shift)
  open import MarkedProbeLine using (Index; top)
  import MarkedDoubleLoopFamily as Family
  import ProbeComparisonAxis

  module A = ProbeComparisonAxis.On B χ₀ v₀ using (entry; reads)

  private
    open import AdamsTerms using (module At)
    module X = At B using (module Classes)

    entry : (i : ℕ) → Family.χ i ≡ A.entry i
    entry 0 = refl
    entry 1 = refl
    entry 2 = refl
    entry 3 = refl
    entry (suc (suc (suc (suc i)))) = refl

  abstract
    reads : (i : Index) →
      Family.Axis.R.C.expression (shift P2 (fst (top i))) (R2 (fst (top i)))
        ≡ ∣ b (fst (top i)) ∣₂
    reads i = cong (λ z → X.Classes.expression P1 42 (λ j → ∣ z j ∣₂)
        (shift P2 (fst (top i))) (R2 (fst (top i)))) (funExt entry)
      ∙ A.reads (top i)

private module MarkedQuaternionicLine where
  -- The normalization uses the same quaternionic projection as
  -- our identified generator in stem three.

  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import HopfReader

  private module MarkedNuNormalization where
    -- The specified quaternionic class fixes the possible h₁ rotation
    -- on K(ℤ,47) × K(ℤ/2,51). This pins an actual component of the
    -- null, independent of the representative of ν or its first lift.

    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (Σ-syntax; _×_)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import StableProfiles
    open import StableTower
    open import StableAugmentation using (module Origin)
    import HopfRow
    import AdamsDoubleReadout as Read
    import StableTimeline
    import MarkedDoubleLoopFamily as Family
    import MarkedSecondLayer
    open ST using (∣_∣₂)

    module Over (t : T₁₂) where
      open StableTimeline.Over t using
        (t₁; X₀; o₀; module B₀; module D₀; X₁; o₁; module B₁; module R₁′; module B₂; X₃; o₃; h₁)

      low : X₃ →∙ MarkedSecondLayer.O
      fst low x = fst (o₃ (0 , tt)) x , fst (o₃ (1 , tt)) x
      snd low j = snd (o₃ (0 , tt)) j , snd (o₃ (1 , tt)) j

      module J = Family.Given B₁.S.q B₂.S.q low
        using (module At; Test; exists; independent; letter; line; same)
      open J public using (Test; module At; line; letter; independent)

      module For (f : S₊∙ 49 →∙ S₊∙ 46) (detects : HopfReader.At.Detects 46 4 49 f) where
        private
          lifts = HopfRow.Step.AtMap.Given.lifts P0 44 X₀ o₀ (0 , tt) 4 4 (R1 2)
            f ∣ o₁ (2 , tt) ∣₂ (2 , refl) refl tt refl (R₁′.incidence (snd t₁) (2 , tt))

          abstract
            bottom : Read.At.Reads 44 (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
            bottom e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

        Marked = Σ[ v ∈ (S₊∙ 49 →∙ X₁) ] Test v × (B₀.S.projection ∘∙ v ≡ f)

        abstract
          exists : T.∥ Marked ∥₁
          exists = T.rec T.squash₁ (λ { (v , nz , e) →
            T.map (λ a → v , a , e ∙ ∘∙-idʳ f)
              (J.exists v (λ z → nz (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 49) refl) ∙ z))) })
            (lifts detects (idfun∙ X₀) bottom)

          unique : (a b : Marked) →
            ∣ At.null (fst a) (fst (snd a)) ∣₂ ≡ ∣ At.null (fst b) (fst (snd b)) ∣₂
          unique (v , a , p) (w , b , q) = independent v w a b
            (isInjective→isMono (B₀.proj 48) (D₀.vacant 48 tt) {x = ∣ v ∣₂} {y = ∣ w ∣₂} (cong ∣_∣₂ (p ∙ sym q)))

  open import Cubical.Foundations.Pointed using (_→∙_)
  open import StableTower using (T₁₂)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-suc)
  open import Cubical.HITs.Pushout using (cofib∙)
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness; suspend-attachment)
  import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Bottom
  open import MarkedAdjointBoundary using (suspend)
  import CayleyDicksonPointedProjection as Quaternionic
  import StemThree.SphereThomSqFour as Four

  private
    module Q = Quaternionic.Q.Hopf.Uniform

    f : (n : ℕ) → S₊∙ (suc (n + 6)) →∙ S₊∙ (suc (n + 3))
    f zero = Quaternionic.projection-pointed
    f (suc n) = suspend (f n)

    bound : (n : ℕ) → 4 ≤ suc (n + 3)
    bound zero = ≤-refl
    bound (suc n) = ≤-suc (bound n)

    abstract
      witness : (n : ℕ) → Witness (cofib∙ (fst (f n))) (suc (n + 3)) 4 (bound n)
      witness zero = Four.Family.witness Q.family Q.northChart Q.totalEquiv
      witness (suc n) = suspend-attachment (fst (f n)) (suc (n + 3)) 4 (bound n) (bound (suc n)) (witness n)

  ν₄₆ : S₊∙ 49 →∙ S₊∙ 46
  ν₄₆ = f 42

  abstract
    detects : HopfReader.At.Detects 46 4 49 ν₄₆
    detects = Bottom.At.detects 44 48 4 (3 , refl) (bound 42) ν₄₆ (witness 42)

  module Over (t : T₁₂) where
    open MarkedNuNormalization.Over t public
    open For ν₄₆ detects public using (Marked; exists; unique)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Nat using (suc)
open import ProbeComparisonAxis using (d)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import StableTower using (T₁₂)
open import StableProfiles using (P1)
open import MarkedProbeRows using (target; module A)
open import MarkedHighNull using (B)
open import MarkedProbeLine using (top)
open import TowerProbeEquations using (module C)

import MarkedProbeRows
import MarkedProbeLine

import MarkedDoubleLoopFamily as Family
import FreeSteenrodLayer
import StableTimeline

import MarkedAxisPath as Axis
open import MarkedSecondLayer using (trim)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc; rCancel; rUnit)

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₃; o₃; module B₁; module B₂; o₂; t₂; module R₂′)
  module N = MarkedQuaternionicLine.Over t
  open N public using (Marked; exists)
  private
    module L = FreeSteenrodLayer.Layer P1 44 using (fundamental; reads)
    module D = Family.Axis.On B₁.S.q L.fundamental L.reads using (j; reads)
    module R = MarkedProbeLine.Read B₂.S.q D.j

  Match = target ≡ N.line

  abstract
    possible : T.∥ Match ∥₁
    possible = R.exists λ i →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc (d (fst (top i))))) refl)
      ∙ D.reads (top i) ∣ o₂ (top i) ∣₂ (R₂′.incidence (snd t₂) (top i))
      ∙ cong (fst (Suspension.up ℤ/2 _ {A = B})) (MarkedProbeEntry.reads i)

  private
    module S = MarkedOctonionicLine.Over t using (Marked; exists; unique; module At; adj)
    κ = trim ∘∙ Ω→ B₂.S.q
    assoc-line : κ ∘∙ S.adj ≡ N.line
    assoc-line = ∘∙-assoc trim (Ω→ B₂.S.q) S.adj
    unassoc : Match → target ≡ κ ∘∙ S.adj
    unassoc p = p ∙ sym assoc-line
    module A₁ = Axis.Given S.adj κ (T.map unassoc possible) using (normalized; obtain)

  view : Match → Axis.read target ≡ Axis.read (κ ∘∙ S.adj)
  view p = cong Axis.read (unassoc p)

  Chosen : Match → Type
  Chosen p = Σ[ a ∈ S.Marked ] ∣ view p ∣₂ ≡
    ∣ A₁.normalized (S.At.null (fst a) (fst (snd a))) ∣₂

  abstract
    obtain : T.∥ Σ[ p ∈ Match ] Chosen p ∥₁
    obtain = T.rec T.squash₁ step S.exists
      where
      step : S.Marked → T.∥ Σ[ p ∈ Match ] Chosen p ∥₁
      step a = T.map (λ { (q , eq) → (q ∙ assoc-line) , a ,
        cong ∣_∣₂ (cong (cong Axis.read)
          (sym (assoc q assoc-line (sym assoc-line)) ∙ cong (q ∙_) (rCancel assoc-line) ∙ sym (rUnit q)) ∙ eq) })
        (A₁.obtain (S.At.null (fst a) (fst (snd a))))

    unique : (p q : Match) → Chosen p → Chosen q → ∣ view p ∣₂ ≡ ∣ view q ∣₂
    unique p q (a , u) (b , v) = u ∙ cong (ST.map A₁.normalized) (S.unique a b) ∙ sym v

    same : (p q : Match) → Chosen p → Chosen q → ∣ cong Axis.read p ∣₂ ≡ ∣ cong Axis.read q ∣₂
    same p q a b = fix p ∙ cong (ST.map (_∙ cong Axis.read assoc-line)) (unique p q a b) ∙ sym (fix q)
      where
      fix : (p : Match) → ∣ cong Axis.read p ∣₂ ≡ ∣ view p ∙ cong Axis.read assoc-line ∣₂
      fix p = cong ∣_∣₂ (sym (cong (cong Axis.read) (compPathr-cancel assoc-line p))
        ∙ cong-∙ Axis.read (unassoc p) assoc-line)
