{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenExponent where

-- The first coordinate is read on a product with η. Its square
-- vanishes already two stages above the sphere.

import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module SeventeenPeriod where
  -- The two late factors are killed simultaneously by doubling.
  -- At the two earlier surviving factors it suffices to know that
  -- one detected representative has order two on the sphere.

  private module SeventeenTail where
    -- The only possible extension in the late pair is split.
    -- The two terms in R9 1 are Sq² Sq¹ on the earlier coordinate
    -- and Sq¹⁸ on the bottom one. Both restrict trivially to the
    -- Moore space on the degree-63 observation.

    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Homotopy.Group.Base using (π')
    import AdamsDoubleReadout as Read

    private module VanishingDoubleEntry where
      -- A complementary form of AdamsDoubleReadout. If the boundary row
      -- vanishes on the mod-two Moore space, then a doubled lift has zero
      -- value under that observation. No choice of lifts is required.
      open import Cubical.Foundations.Pointed
      open import Cubical.Data.Nat.Base using (ℕ; suc)
      open import Cubical.Data.Sigma using (_×_)
      open import Cubical.HITs.Sn.Base using (S₊∙)
      open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
      import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
      import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
      import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
      import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Layer
      open import SteenrodChains using (Profile)
      open import AdamsStage using (Spots)
      open import BinaryTowerLES using (V; module Observation; module SphereDouble; module Op)
      import SuspensionDoubling as Double
      open ST using (∣_∣₂)

      module At (k : ℕ) (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
        open Read.At k using (S; n; C; twice)
        open Observation P b X o using (Y; proj; module E) renaming (module S to Stage)
        private
          module A = Layer.Evaluation.E Stage.q
          module D = LES.Sequence Stage.projection ℤ/2 n using (connecting)
          module M = LES.Sequence twice ℤ/2 n
          module H = Exact.Functor ℤ/2 (suc n) using (compose)
        module With (a : coHomRed n ℤ/2 Y) (da : coHomRed (suc n) ℤ/2 E.L)
          (boundary : coHomFun∙ (suc n) A.evaluation da ≡ fst D.connecting a)
          (empty : (z : C →∙ E.L) → coHomFun∙ (suc n) z da ≡ 0ₕ∙ _) where
          abstract
            vanishes : (u : S →∙ X) (v : S →∙ Y) → Stage.projection ∘∙ v ≡ u ∘∙ twice →
              coHomFun∙ n v a ≡ 0ₕ∙ n
            vanishes u v p = M.connecting-injective-if-restriction-zero
              (Double.At.Binary.zero-mod-two (S₊∙ (suc k)) (suc k)) _
              (sym (Q.In.connecting-square ℤ/2 n a) ∙ cong (coHomFun∙ (suc n) Q.map) (sym boundary)
                ∙ H.compose Q.map A.evaluation da ∙ empty (A.evaluation ∘∙ Q.map))
              where
              module Q = Square.At twice Stage.projection v u (λ x → cong (λ z → fst z x) (sym p))

            lift : (x : π' n X) → T.∥ Σ[ v ∈ (S →∙ Y) ] (coHomFun∙ n v a ≡ 0ₕ∙ n)
              × (fst (proj (suc k)) ∣ v ∣₂ ≡ Op.twice (V (suc k) X) x) ∥₁
            lift = ST.elim (λ _ → isProp→isSet T.squash₁) λ u → T.map
              (λ { (v , p) → v , vanishes u v p , cong ∣_∣₂ (p ∙ SphereDouble.double k u) })
              (Read.At.Along.double k P b X o u)

    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import BinaryTowerLES using (V; module Op)
    open import StableProfiles
    open import StableTower
    import StableTimeline
    import StableDivision

    import TwoCellOperations as Cell
    open ST using (∣_∣₂)

    module Over (t : T₁₂) where
      open StableTimeline.Over t using
        (t₉; t₈; X₈; o₈; module B₈; o₉; module B₉; module C₉; X₁₀; module B₁₀; module C₁₀; module B₁₁;
         module C₁₁; h₁)
      module R₉′ = Step₉.M.B (x₈ t₈) using (incidence; boundary)
      module L₉ = C₉.Axis (1 , tt) using (r; kernel)
      p = compGroupHom (B₉.proj 62) (B₈.proj 62)

      private
        module A = VanishingDoubleEntry.At.With 61 P8 37 X₈ o₈
          ∣ o₉ (1 , tt) ∣₂ (R₉′.boundary (1 , tt)) (R₉′.incidence (snd t₉) (1 , tt))
          (λ z → Cell.AtLayer.Along.vanishes P8 36 26 (Read.At.twice 61) z (R9 1) tt)

      abstract
        lift : (x : π' 63 X₈) → isInIm p (Op.twice (V 62 X₈) x)
        lift x = T.rec T.squash₁ (λ { (v , off , e) → T.map
          (λ { (w , q) → w , cong (fst (B₈.proj 62)) q ∙ e })
            (L₉.kernel tt ∣ v ∣₂ off) }) (A.lift x)

        halves : Op.Halves (V 62 X₁₀)
        halves = B₁₀.div 62 (C₁₀.absent 62 tt) (B₁₁.div 62 (C₁₁.absent 62 tt)
          (StableDivision.positive t 16 (3 , refl)))

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import BinaryTowerLES using (V; module Op)
  open import TowerEstimate using (Separated)
  open import TowerImage using (Zero; module Through)
  open import StableTower
  import DyadicPowers
  import StableTimeline
  import DoubleMarks

  import SeventeenEstimate
  open ST using (∣_∣₂)
  open IsGroupHom

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (t₄; X₀; module B₀; module C₀; module B₁; module C₁; module B₂; module C₂; X₃; module B₃;
       module C₃; module B₄; module B₅; module C₅; module B₆; module C₆; module B₇; module C₇)
    open SeventeenEstimate.Over t
    private
      module L = SeventeenTail.Over t using (halves; lift; p)
      module X = GroupStr (snd (V 62 X₀))

      module R₅ = C₅.Axis (6 , tt) using (r; kernel; dichotomy)
      module R₆ = C₆.Axis (6 , tt) using (r; kernel; dichotomy)
      module R₇ = C₇.Axis (4 , tt) using (r; kernel; dichotomy)
    module R₃ = C₃.Axis (7 , tt) using (r; kernel; dichotomy)
    double = DyadicPowers.At.mul (Group→AbGroup (V 62 X₀) (π'-comm 61 {A = S₊∙ 46})) 1
    g₃ = compGroupHom f₃ double
    g₄ = compGroupHom f₄ double
    g₅ = compGroupHom f₅ double
    g₆ = compGroupHom f₆ double
    g₇ = compGroupHom f₇ double
    g₈ = compGroupHom f₈ double

    Early = T.∥ Σ[ x ∈ π' 63 X₃ ] (¬ isInKer R₃.r x) × isInKer g₃ x ∥₁
    private
      module U₃ = Through.Axis (B₃.proj 62) g₃ R₃.r (R₃.kernel tt) using (descend-one)
      module U₅ = Through.Axis (B₅.proj 62) g₅ R₅.r (R₅.kernel tt) using (descend-one)
      module U₆ = Through.Axis (B₆.proj 62) g₆ R₆.r (R₆.kernel tt) using (descend-one)
      module U₇ = Through.Axis (B₇.proj 62) g₇ R₇.r (R₇.kernel tt) using (descend-one)
      abstract
        final-pair : Separated f₀ → Zero g₈
        final-pair sep = DoubleMarks.Last.ends L.p f₈ L.lift
          (sep (compGroupHom L.p f₈) L.halves)

        descend : A.A.Source → Zero g₈ → Zero g₅
        descend s z = T.rec prop (λ { (u , nz , e) → T.rec prop (λ { (v , live , p) →
          let u₂ = sym (pres· (snd f₅) ∣ u ∣₂ ∣ u ∣₂) ∙ cong (fst f₄) e ∙ pres1 (snd f₄)
              v₂ = cong (fst g₅) p ∙ pres· (snd g₅) ∣ u ∣₂ ∣ u ∣₂
                ∙ cong (fst double) u₂ ∙ pres1 (snd double)
          in T.rec prop (λ { (w , hit , q) →
            U₅.descend-one (U₆.descend-one (U₇.descend-one z ∣ w ∣₂
                (cong (fst g₆) q ∙ pres· (snd g₆) ∣ v ∣₂ ∣ v ∣₂
                  ∙ cong (fst double) v₂ ∙ pres1 (snd double)) (R₇.dichotomy ∣ w ∣₂ hit))
              ∣ v ∣₂ v₂ (R₆.dichotomy ∣ v ∣₂ live))
            ∣ u ∣₂ u₂ (R₅.dichotomy ∣ u ∣₂ nz) }) (A.A.D.step₆ v live) }) (A.A.D.step₅ u nz) }) s
          where
          prop : isProp (Zero g₅)
          prop = isPropΠ λ _ → X.is-set _ _

    abstract
      exponent : Separated f₀ → A.A.Source → A.M.Missing → Early → Zero double
      exponent sep s h = T.rec (isPropΠ λ _ → X.is-set _ _) (λ { (x , nz , p) →
        Through.descend (B₀.proj 62) double (C₀.all 62 tt)
          (Through.descend (B₁.proj 62) (compGroupHom f₁ double) (C₁.all 62 tt)
            (Through.descend (B₂.proj 62) (compGroupHom f₂ double) (C₂.all 62 tt)
              (U₃.descend-one (Through.descend (B₄.proj 62) g₄ (lift₄ h)
                (descend s (final-pair sep))) x p (R₃.dichotomy x nz)))) })

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import BinaryTowerLES using (V; module Op)
open import FiniteBinaryExtensions using (Two)
open import StableTower
open import HopfWitnesses using (η₆₂; eta62)
open import SeventeenUpper using (G; separated)
import StableTimeline
import StableHopfReadings
import SeventeenEstimate

import SixteenSource
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = GroupStr (snd (Stem.G 1 59))
  module B = GroupStr (snd G)
  abstract
    order : Op.twice (Stem.G 1 59) ∣ η₆₂ ∣₂ ≡ A.1g
    order = cong (∣ η₆₂ ∣₂ A.·_) (sym (A.·IdR ∣ η₆₂ ∣₂))
      ∙ Chart.period 1 (Stem.G 1 59) (first 59) ∣ η₆₂ ∣₂

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₂; h₁)
  open SeventeenEstimate.Over t using (f₂)
  open SixteenSource.Over t using (module E; source; missing)
  private module P = SeventeenPeriod.Over t
  module H = StableHopfReadings.Over.StarEta t η₆₂ using (lifts)

  private
    abstract
      involution : (v : S₊∙ 62 →∙ X₂) → Op.twice (V 62 X₂) ∣ v ∘∙ η₆₂ ∣₂ ≡ Op.1g (V 62 X₂)
      involution v = sym (pres· (snd (π'∘∙Hom 62 v)) ∣ η₆₂ ∣₂ ∣ η₆₂ ∣₂)
        ∙ cong (fst (π'∘∙Hom 62 v)) order ∙ pres1 (snd (π'∘∙Hom 62 v))

  abstract
    early : P.Early
    early = T.rec T.squash₁ (λ { (v , nz , _) → T.map
      (λ { (w , hit , e) → ∣ w ∣₂ , hit ,
        cong (λ z → Op.twice G (fst f₂ ∣ z ∣₂)) e
        ∙ sym (pres· (snd f₂) ∣ v ∘∙ η₆₂ ∣₂ ∣ v ∘∙ η₆₂ ∣₂)
        ∙ cong (fst f₂) (involution v) ∙ pres1 (snd f₂) }) (H.lifts eta62 v nz) }) E.represent

    exponent : Two G
    exponent = P.exponent separated source missing early

abstract
  twice : Two G
  twice = T.rec (isPropΠ λ _ → B.is-set _ _) Over.exponent exists₁₂
