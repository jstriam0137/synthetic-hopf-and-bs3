{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeWideCharacter where

-- A preferred linear functional on the comparison fibre.
-- Its values on the three new transgressions are fixed by the
-- projective and real probes, independently of any tower data.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module ProbeCalibratedEquation where
  -- The two comparison coordinates carry the integral equation itself.
  -- The extra integral variable contributes Sq⁷ Sq¹ by the Adem relations,
  -- hence contributes zero on reduction.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; Sq⁺∙)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
  open import AdamsTerms using (H; module At)
  open import ProbeCalibratedBasis using (R; q₃; q₅)
  open import ProbeCalibratedSpace using (Integral; module Using)
  open import TowerProbeEquations using (module C; module I)
  open import TowerProbe using (G)
  open import TowerProbeComparison using (X; g)
  open import ProbeComparisonEntries using (α; ν; χ; third; fifth)
  open import ProbeBeforeSeven using (q)
  import TowerProbeComparison as E
  open IsGroupHom

  private
    module A = At X
    module V = AbGroupStr (snd A.V)
    module B = AbGroupStr (snd (H X 55))
    module L = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 47) ∣ χ ∣₂) using (sound)
    module M = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 51) ∣ ν ∣₂)

    x₄ = SqRed⁺ 51 4 ∣ α ∣₂
    v₂₂ = SqRed⁺ 53 2 (SqRed⁺ 51 2 ∣ ν ∣₂)
    χ₄₄ = SqRed⁺ 51 4 (SqRed⁺ 47 4 ∣ χ ∣₂)
    χ₂₄₂ = SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ χ ∣₂))

    abstract
      close : SqRed⁺ 47 1 ∣ χ ∣₂ ≡ 0ₕ∙ 48
      close = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 48) refl)
        ∙ cong (coHomFun∙ 48 E.c) (E.I.gap (Sq⁺∙ 47 1 ∘∙ E.I.s))
        ∙ pres1 (snd (coHomHom∙ 48 E.c))

      remove : χ₄₄ +ₕ∙ χ₂₄₂ ≡ 0ₕ∙ 55
      remove = A.R.faithful 55 _ _ (pres· (snd (A.R.embed 55)) χ₄₄ χ₂₄₂
        ∙ cong₂ V._+_ (A.R.word-agrees 47 (4 ∷ 4 ∷ []) ∣ χ ∣₂)
          (A.R.word-agrees 47 (2 ∷ 4 ∷ 2 ∷ []) ∣ χ ∣₂ ∙ sym (V.+IdR _))
        ∙ sym (L.sound 8 ((4 ∷ 4 ∷ []) ∷ (2 ∷ 4 ∷ 2 ∷ []) ∷ []))
        ∙ L.sound 8 ((7 ∷ 1 ∷ []) ∷ []) ∙ V.+IdR _
        ∙ sym (A.R.word-agrees 47 (7 ∷ 1 ∷ []) ∣ χ ∣₂)
        ∙ cong (fst (A.R.embed 55))
            (cong (SqRed⁺ 48 7) close ∙ pres1 (snd (SqRed⁺Hom {A = X} 48 7))))

      square : v₂₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂)
      square = A.R.faithful 55 _ _ (A.R.word-agrees 51 (2 ∷ 2 ∷ []) ∣ ν ∣₂
        ∙ sym (V.+IdR _) ∙ sym (M.sound 5 ((2 ∷ 2 ∷ []) ∷ []))
        ∙ M.sound 5 ((3 ∷ 1 ∷ []) ∷ []) ∙ V.+IdR _
        ∙ sym (A.R.word-agrees 51 (3 ∷ 1 ∷ []) ∣ ν ∣₂))

      exchange : (x y z r : fst (H X 55)) →
        (x +ₕ∙ y) +ₕ∙ (z +ₕ∙ r) ≡ (z +ₕ∙ x) +ₕ∙ (y +ₕ∙ r)
      exchange x y z r = B.+Assoc (x +ₕ∙ y) z r
        ∙ cong (_+ₕ∙ r) (B.+Comm (x +ₕ∙ y) z ∙ B.+Assoc z x y)
        ∙ sym (B.+Assoc (z +ₕ∙ x) y r)

      first : coHomFun∙ 55 q (SqRed⁺ 51 4 ∣ q₃ ∣₂) ≡ x₄ +ₕ∙ χ₄₄
      first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
        ∙ cong (SqRed⁺ 51 4) third
        ∙ pres· (snd (SqRed⁺Hom {A = X} 51 4)) ∣ α ∣₂ (SqRed⁺ 47 4 ∣ χ ∣₂)

      second : coHomFun∙ 55 q (SqRed⁺ 53 2 ∣ q₅ ∣₂) ≡ v₂₂ +ₕ∙ χ₂₄₂
      second = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
        ∙ cong (SqRed⁺ 53 2) fifth
        ∙ pres· (snd (SqRed⁺Hom {A = X} 53 2)) (SqRed⁺ 51 2 ∣ ν ∣₂)
            (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ χ ∣₂))

  abstract
    original : coHomFun∙ 55 q R ≡ coHomFun∙ 55 g C.h
    original = pres· (snd (coHomHom∙ 55 q)) (SqRed⁺ 51 4 ∣ q₃ ∣₂) (SqRed⁺ 53 2 ∣ q₅ ∣₂)
      ∙ cong₂ _+ₕ∙_ first second ∙ exchange x₄ χ₄₄ v₂₂ χ₂₄₂
      ∙ cong₂ _+ₕ∙_ (cong (_+ₕ∙ x₄) square) remove ∙ B.+IdR _
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)

  module On (a : Integral) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    abstract
      pull : coHomFun∙ 55 (Using.q a) R ≡ ∣ I.s ∘∙ (c ∘∙ g) ∣₂
      pull = T.rec (squash₂ _ _) (λ p → cong (λ j → coHomFun∙ 55 j R) p
        ∙ original ∙ cong (coHomFun∙ 55 g) (sym e) ∙ cong ∣_∣₂ (∘∙-assoc I.s c g)) (Using.original a)

private module ProbeFirstComparison where
  -- Mark the transgression Sq⁶ Sq² Sq¹ q₃ by its value on the
  -- projective pair. Distinct nullhomotopies on that pair agree because
  -- its degree-50 binary cohomology vanishes.

  open import Cubical.Homotopy.Loopspace using (Ω)

  private module ProbeFirstMark where
    -- Mark the transgression Sq⁶ Sq² Sq¹ q₃ by its value on the
    -- projective pair. Distinct nullhomotopies on that pair agree because
    -- its degree-50 binary cohomology vanishes.

    private module PointedNullGap where
      -- Tracks of nullhomotopies of pointed maps are themselves pointed
      -- maps to a loop space. The formulation avoids any loop adjunction.

      open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit)

      module On (X Y : Pointed₀) where
        B = const∙ X Y

        loop : (B ≡ B) → X →∙ Ω Y
        fst (loop p) x i = fst (p i) x
        snd (loop p) j i = snd (p i) j

        track : (X →∙ Ω Y) → B ≡ B
        fst (track q i) x = fst q x i
        snd (track q i) j = snd q j i

        abstract
          unique : ((u : X →∙ Ω Y) → T.∥ u ≡ const∙ _ _ ∥₁) →
            {v : X →∙ Y} (p q : v ≡ B) → T.∥ p ≡ q ∥₁
          unique gap p q = T.map (λ h → rUnit p ∙ cong (p ∙_) (sym (cong track h))
            ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)) (gap (loop (sym p ∙ q)))

    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
    import Cubical.HITs.SetTruncation as ST
    open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
    open import SuspendedProjectiveClass using (K)
    open import AdamsTerms using (H)
    open import ProbeCalibratedBasis using (κ₁; q₃)
    open import ProbeComparisonProduct using (_∧c_)
    open import ProbeCalibratedSpace using (Integral)
    open import ProbeCharacter using (χ)
    open import TowerProbe using (G)
    import TowerProbeComparison as E
    import ProbeSecondaryClass as S
    import ProbeCalibratedSpace

    import MeasuredFibreClass as Mark
    import FibreBoundaryNaturality as Natural

    module Given (T₀ : Pointed₀) (test : χ T₀) (joint : T₀ →∙ S.Z)
      (possible : T.∥ S.q ∘∙ joint ≡ const∙ _ _ ∥₁)
      (gap : (u : T₀ →∙ Ω (K 51)) → T.∥ u ≡ const∙ _ _ ∥₁)
      (a : Integral) (read : χ E.X) where
      private
        module A = Mark.On S.q
          (isConnectedSubtr 42 10 (isConnectedKn 50) ∧c isConnectedSubtr 42 6 (isConnectedKn 46))
          (isConnectedSubtr 43 9 (isConnectedEM 51)) 53 (28 , refl) S.top
        Null = S.q ∘∙ joint ≡ const∙ _ _
        module L (e : Null) = PointedLift S.q joint e

        abstract
          choice : (p q : Null) → T.∥ L.pointed-lift p ≡ L.pointed-lift q ∥₁
          choice p q = T.map (cong L.pointed-lift) (PointedNullGap.On.unique T₀ (K 51) gap p q)

          supply : T.∥ A.Family ∥₁
          supply = T.map (λ s → fst s , fst (snd (snd s))) S.exists

      module C = ProbeCalibratedSpace.Using a using (module From; j)
      private module R = Mark.Read 53 (compGroupHom (SqRed⁺Hom 53 6) test) Null possible L.pointed-lift choice

      module At (U : Pointed₀) (p : U →∙ G) where
        open C.From U p
        private
          sq : q₃ ∘∙ f ≡ S.q ∘∙ (C.j ∘∙ to-X)
          sq = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl
          module M = A.Along f to-X read C.j q₃
            (Natural.Square.natural f S.q (C.j ∘∙ to-X) q₃ sq) R.functional supply using (make)

        abstract
          mark : ((z : fst (H S.Z 59)) → fst read (coHomFun∙ 59 C.j z) ≡
              fst test (coHomFun∙ 59 joint z)) → Mark.Mark f to-X read κ₁
          mark agrees = M.make (λ Y → SqRed⁺Hom {A = Y} 53 6) (SqRed⁺ 54 6 S.top)
            (λ s → S.N.square 53 6 (fst s) S.top (snd s))
            (SqRed⁺-natural 53 6 S.p)
            (λ z → agrees (SqRed⁺ 53 6 z) ∙ cong (fst test) (SqRed⁺-natural 53 6 joint z)
              ∙ sym (R.along S.p joint L.lift-square z))
            {κ = κ₁} (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels using (isOfHLevelPath')
  open import Cubical.Homotopy.Connected using (isConnectedPath)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  import Cubical.HITs.SetTruncation as ST
  open import SuspendedProjectiveClass using (K)
  import ProbeCalibratedSpace
  open import ProbeCharacter using (χ)
  import TowerProbeComparison as E
  import ProbeFirstMonomial as T₀
  import ProjectiveOverlap
  import ProbeSecondaryRead
  import ProbeSecondaryClass as S
  import ProbeCalibratedSpace

  module N = ProbeSecondaryRead.On T₀.c (fst T₀.pair) (fst (snd T₀.pair))
    (fst (snd (snd T₀.pair))) (snd (snd (snd T₀.pair)))

  abstract
    gap : (u : T₀.X →∙ Ω (K 51)) → T.∥ u ≡ const∙ _ _ ∥₁
    gap = ProjectiveOverlap.clear 39 5 (Ω (K 51))
      (isConnectedPath 51 (isConnectedEM 51) (pt (K 51)) (pt (K 51)))
      (isOfHLevelPath' 52 (hLevelEM ℤ/2 51) (pt (K 51)) (pt (K 51)))

  module Given (test : χ T₀.X) = ProbeFirstMark.Given T₀.X test N.joint (Iso.fun ST.PathIdTrunc₀Iso N.null) gap

open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.ZCohomology.GroupStructure as Int
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import AdamsTerms using (H)
open import ProbeCharacter using (module B; χ)
open import ProbeCalibratedBasis using (Y; Basis)
import ProbeCalibratedBasis as Columns
import ProbeJointMark
open import ProbeCalibratedSpace using (Integral)
open import ProbeComparisonProduct using (_∧c_; below)
open import ProbeComparisonEntries using (α)
open import ProbeJointInput using (d; module L)
open import ProbeCalibratedKernel using (e₁; e₂; e₃)
open import SingleEMBasis using (module Window)
open import TowerProbe using (G)
open import TowerProbeComparison using (X; g)
open import ChosenProbe using (c; reads; U)
import ChosenProbe as Ch
import ProbePlus
import ProbePlusComparison
import ProbeBeforeSeven
private module Plus = ProbePlus.On c reads
open Plus using (U⁺; project) renaming (d to back)
import BinaryBockstein as β
import PointwiseFibreReduction
import ProbeCupChoice
import ProbeIntegralEquation
import ProbeJointChoice
import ProbeCalibratedSpace
import ProbeCalibratedKernel

import ProbeCalibratedReadings
import ProbeCalibratedRange
import ProbeCalibratedExtension
import ProbeCharacterInputs as Inputs
import ProbeComparisonRange as Range

import ProbeFirstMonomial
import ProbeJointCharacter
import ProbeJointLift
import ProbeJointWords
import ProbeSuspendedReal as A
import ProbeMeasurement
import TowerProbeLines as P
import TowerProbeTests as Tests
import TowerProbeSecond as S
import TowerProbeBaseKernel

private
  module K = TowerProbeBaseKernel.From (c , reads) using (detect; mono53; mono54; onto52; onto53)
  module D = Inputs.Given ProbeFirstMonomial.pair using (i; integral; whole)
  module J = ProbeJointCharacter.With P.χp S.χv′ D.i using (base; on-G; test)
  module Live = ProbeJointWords.On P.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
    using (x8)
  module Measure = ProbeMeasurement.On c reads using (pull59)
  module M = ProbeIntegralEquation.Given ProbeCupChoice.chosen using (right)
  module R = ProbePlusComparison.On (c , reads) using (module At; base; middle; reflect)
  module N₂ = R.At 52 8 refl (29 , refl) using (cover)
  module N₃ = R.At 53 7 refl (28 , refl) using (cover; inject)
  module N₄ = R.At 54 6 refl (27 , refl) using (inject)
  module N₉ = R.At 59 1 refl (22 , refl) using (cover; ker)
  module F = Exact.Functor ℤ/2 59 using (compose; homotopy)
  module V = ProbeCalibratedReadings.On A.ψ A.three A.two-one using (five; four-one)
  open J using (test)

  abstract
    on-axis : (y : typ A.T) → fst c (fst (g ∘∙ d) y) ≡
      fst (β.At.β 53 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ A.v))) y
    on-axis y = cong (λ z → fst (β.At.β 53 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ A.v))) y Int.+ₖ z)
      (snd M.right) ∙ Int.rUnitₖ 55 _

    high : isConnected 47 (typ Y)
    high = isConnectedSubtr 47 5 (isConnectedEM 51) ∧c
      (isConnectedSubtr 47 7 (isConnectedEM 53) ∧c isConnectedSubtr 47 13 (isConnectedEM 59))

module On (a : Integral) (at-zero : (y : typ A.T) → fst (fst a) (fst (g ∘∙ d) y) ≡ pt L.Z) where
  private module W₀ = ProbeCalibratedSpace.Using.From a U⁺ project using (W; f; r; to-G; to-U; to-X; π)
  open W₀ public using (W; to-X; to-U; to-G; π; f; r)
  private
    module Old = ProbeCalibratedSpace.Using.From a U Ch.to-G using (f; same; to-X)
    module M₀ = ProbeCalibratedSpace.Using a using (q)
    module F₆ = Exact.Functor ℤ/2 60 using (compose)
    module C = ProbeCalibratedRange.On U⁺ project R.base R.middle P.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
      (Window.generate 50 8 (42 , refl)) (Window.generate 52 6 (46 , refl)) (Window.generate 58 0 (58 , refl))
      Inputs.low Inputs.high a using (module Given)
    module Z = C.Given (N₂.cover K.onto52) (N₃.cover K.onto53) (N₃.inject K.mono53) (N₄.inject K.mono54)
      (λ z e → K.detect z (N₉.ker z e)) using (kernel; onto; rotation)
    module F₁ = ProbeFirstComparison.Given Tests.FirstTest.test a test using (module At)
    module F₂ = ProbeJointChoice.Given a at-zero (β.At.β 0) (β.At.nonzero 0)
      (β.At.β 53) (PointwiseFibreReduction.At.null 52) c on-axis (Range.source ∧c Range.integral)
      (ProbeCalibratedEquation.On.pull a c reads) test using (module At)
    module Joint = F₂.At U⁺ project (λ x i → fst (snd (fst x) i)) using (second; third; together)
    module Lift₁ = ProbeJointLift.On P.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
      (Window.generate 50 8 (42 , refl)) a using (reads)
    module Ex = ProbeCalibratedExtension.From f to-X test (isConnectedSubtr 42 4 R.middle)
      ProbeJointChoice.connected (SqRed⁺ 51 8 ∣ α ∣₂) Live.x8 (Z.onto (N₉.cover Measure.pull59))
      using (module Given)

    abstract
      basis : Basis f e₁ e₂ e₃
      basis z p = T.rec (squash₂ _ _) (λ (t : Old.f ≡ ProbeBeforeSeven.From.f U Ch.to-G) →
        ProbeCalibratedKernel.On.basis c reads z
          (cong (λ h → coHomFun∙ 60 h z) (sym t) ∙ sym (F₆.compose Old.to-X M₀.q z)
            ∙ R.reflect (coHomFun∙ 60 M₀.q z) (F₆.compose to-X M₀.q z ∙ p))) Old.same

      compare : (z : fst (H G 59)) → coHomFun∙ 59 π (coHomFun∙ 59 g z) ≡
        coHomFun∙ 59 to-U (coHomFun∙ 59 back (coHomFun∙ 59 Ch.to-G z))
      compare z = F.compose π g z ∙ F.homotopy _ (project ∘∙ to-U) (λ _ → refl) z
        ∙ sym (F.compose to-U project z) ∙ cong (coHomFun∙ 59 to-U) (sym (F.compose back Ch.to-G z))

    module E = Ex.Given e₁ e₂ e₃ basis Z.kernel (F₁.At.mark U⁺ project Lift₁.reads)
      (Joint.second V.five) (Joint.third V.four-one) using (agrees; character; second; third)

  abstract
    character : χ W
    character = E.character

    agrees : (z : fst (H X 59)) → fst character (coHomFun∙ 59 π z) ≡ fst test z
    agrees = E.agrees

    balanced : ProbeJointMark.Balanced f Columns.R character
    balanced = Joint.together V.five V.four-one E.character
      (E.second dual₁₂ dual₂₂ dual₃₂) (E.third dual₁₃ dual₂₃ dual₃₃)
      where open ProbeCalibratedKernel

    equal54 : (z : fst (H X 54)) → fst test (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡
      fst test (SqRed⁺ 54 5 z)
    equal54 z = V.four-one z ∙ sym (V.five z)

    full : isConnected 46 (typ W)
    full = Range.fibre f R.middle high

    gap44 : (x : fst (H W 44)) → x ≡ 0ₕ∙ 44
    gap44 = below W 44 full

    kills : (x : fst (H W 52)) (y : fst (H W 53)) →
      fst character (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
        (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x)) ≡ false
    kills x y = T.rec (B.is-set _ _) (λ { (v , t , h) →
      cong (fst character) (sym h) ∙ agrees v ∙ t }) (Z.rotation x y)

    original : (z : fst (H G 59)) → fst character
      (coHomFun∙ 59 to-U (coHomFun∙ 59 back (coHomFun∙ 59 Ch.to-G z))) ≡
      fst J.on-G z
    original z = cong (fst character) (sym (compare z)) ∙ agrees (coHomFun∙ 59 g z) ∙ J.base z
