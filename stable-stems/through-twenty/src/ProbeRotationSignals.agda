{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationSignals where

-- On U⁺ × K(ℤ,47), restrict to U⁺ to read the nonzero
-- coefficient. The lift of the first relation is pulled back from
-- the universal pair of integral reductions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)

private module ProbeRotationBalance where
  -- Equality of the two readings on all degree-54 classes follows
  -- from the base, the joint mark, and the Bockstein of the first lift.
  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import ProbeCalibratedBasis using (Y; top; R)
  open import ProbeCharacter using (χ)
  open import ProbeJointMark using (Balanced)
  open import BinarySubspace
  import BinaryDetectedSpan
  import ProbeAdem
  import ProbeRotationSpan as Span
  import StableFiberCohomology as LES
  import FibreBoundaryNaturality as Natural
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

  module Over {D X : Pointed₀} (f : D →∙ Y) (p : D →∙ X)
      (d : isConnected 42 (typ D)) (c : isConnected 43 (typ Y))
      (onto : isSurjective (coHomHom∙ {G = ℤ/2} 54 p))
      (φ : χ X) (ψ : χ (fiber∙ f)) where
    W = fiber∙ f
    r : W →∙ D
    r = fst , refl
    π = p ∘∙ r
    private
      module A = LES.At 40 f d c using (module Range)
      module L = A.Range ℤ/2 54 (27 , refl) using (module D; module High; boundary; kernel; δ)
      module F = Exact.Functor ℤ/2 54 using (compose)
      module N = Natural.Over f using (Boundary; square)

      a b : AbGroupHom (H W 54) Scalars
      a = compGroupHom (SqRed⁺Hom 54 1) (compGroupHom (SqRed⁺Hom 55 4) ψ)
      b = compGroupHom (SqRed⁺Hom 54 5) ψ
      P : Subspace (H W 54)
      P = equalizer {V = Scalars} a b

      abstract
        reads : (v : fst (H W 54)) (z : fst (H Y 55)) → N.Boundary 54 v z → fst L.δ v ≡ z
        reads v z e = cong L.High.down (sym e) ∙ retEq (fst L.High.iso) z

    module With (agrees : (z : fst (H X 59)) → fst ψ (coHomFun∙ 59 π z) ≡ fst φ z)
        (equal : (z : fst (H X 54)) → fst φ (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡ fst φ (SqRed⁺ 54 5 z))
        (kills : (z : fst (H W 53)) → fst ψ (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false)
        (test : AbGroupHom (H D 55) Scalars) (live : fst test (coHomFun∙ 55 f Span.A) ≡ true)
        (first : T.∥ Σ[ v ∈ fst (H W 53) ] N.Boundary 53 v top ∥₁)
        (joint : Balanced f R ψ) where
      private
        abstract
          ground : (z : fst (H X 54)) → has P (coHomFun∙ 54 π z)
          ground z = cong (fst ψ) (sym (SqRed⁺-natural 55 4 π (SqRed⁺ 54 1 z)
                ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 54 1 π z)))
            ∙ agrees (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ∙ equal z
            ∙ sym (agrees (SqRed⁺ 54 5 z)) ∙ cong (fst ψ) (SqRed⁺-natural 54 5 π z)

          ker : (v : fst (H W 54)) → isInKer L.δ v → has P v
          ker v e = T.rec (prop P v) (λ { (z , s) → T.rec (prop P v) (λ { (x , t) →
            subst (has P) (sym (F.compose r p x) ∙ cong (coHomFun∙ 54 r) t ∙ s) (ground x) }) (onto z) })
            (L.D.kernel-connecting-image-restriction v
              (sym (L.boundary v) ∙ cong L.High.pull e ∙ pres1 (snd L.High.iso)))

        module S = BinaryDetectedSpan.Over L.δ (At.red-two W 54) (At.red-two Y 55) P ker Span.A
          (compGroupHom (coHomHom∙ 55 f) test) live (λ v → cong (fst test) (L.kernel v) ∙ pres1 (snd test))
          using (detected; exhaust; include; span)

        abstract
          top-axis : has S.span Span.B
          top-axis = T.rec (prop S.span Span.B) (λ { (v , t) → S.include (SqRed⁺ 53 1 v) Span.B
            (reads _ Span.B (N.square 53 1 v top t))
            (cong (fst ψ) (cong (SqRed⁺ 55 4) (ProbeAdem.Rotation.closed-at W 53 v)
              ∙ pres1 (snd (SqRed⁺Hom 55 4))) ∙ pres1 (snd ψ) ∙ sym (kills v)) }) first

          joint-axis : has S.span R
          joint-axis = T.rec (prop S.span R) (λ { (v , t , h) → S.include v R (reads v R t) h }) joint

      abstract
        all : (z : fst (H W 54)) → fst ψ (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡ fst ψ (SqRed⁺ 54 5 z)
        all = S.exhaust (Span.On.all S.span S.detected top-axis joint-axis)

private module ProbeThirdMark where
  open IsGroupHom

  open import TowerProbeEquations using (module C; module I)
  open import TowerProbe using (G; P; ip; iv; a; x)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; _+ₖ_)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  import TowerProbeLines as A
  import TowerProbeSecond as V
  import ProbeBlend as Mix
  import ProbePlusMeasurements

  private
    module B = AbGroupStr (snd Scalars)
    abstract
      xₚ : coHomFun∙ 51 ip ∣ x ∣₂ ≡ ∣ a ∣₂
      xₚ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51)
        (funExt λ y → cong (fst a y +ₖ_) (snd (Sq⁺∙ 48 3)) ∙ rUnitₖ 51 _))
      xᵥ : coHomFun∙ 51 iv ∣ x ∣₂ ≡ 0ₕ∙ 51
      xᵥ = cong ∣_∣₂ (constantPointed≡ _ (funExt λ y → snd x))

      swap : {A B : Pointed₀} (f : A →∙ B) (z : fst (H B 51)) →
        coHomFun∙ 63 f (SqRed⁺ 53 10 (SqRed⁺ 51 2 z)) ≡
        SqRed⁺ 53 10 (SqRed⁺ 51 2 (coHomFun∙ 51 f z))
      swap f z = SqRed⁺-natural 53 10 f (SqRed⁺ 51 2 z) ∙ cong (SqRed⁺ 53 10) (SqRed⁺-natural 51 2 f z)

      detects : fst Mix.χ₀ (SqRed⁺ 53 10 (SqRed⁺ 51 2 ∣ x ∣₂)) ≡ true
      detects = cong₂ B._+_
        (cong (fst A.χ) (swap ip ∣ x ∣₂ ∙ cong (λ z → SqRed⁺ 53 10 (SqRed⁺ 51 2 z)) xₚ) ∙ A.observe102)
        (cong (fst V.χv) (swap iv ∣ x ∣₂ ∙ cong (SqRed⁺ 53 10)
          (cong (SqRed⁺ 51 2) xᵥ ∙ pres1 (snd (SqRed⁺Hom 51 2))) ∙ pres1 (snd (SqRed⁺Hom 53 10)))
          ∙ pres1 (snd V.χv))

      swap₄ : {A B : Pointed₀} (f : A →∙ B) (z : fst (H B 51)) →
        coHomFun∙ 63 f (SqRed⁺ 55 8 (SqRed⁺ 51 4 z)) ≡
        SqRed⁺ 55 8 (SqRed⁺ 51 4 (coHomFun∙ 51 f z))
      swap₄ f z = SqRed⁺-natural 55 8 f (SqRed⁺ 51 4 z) ∙ cong (SqRed⁺ 55 8) (SqRed⁺-natural 51 4 f z)

      detects₄ : fst Mix.χ₀ (SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ x ∣₂)) ≡ true
      detects₄ = cong₂ B._+_
        (cong (fst A.χ) (swap₄ ip ∣ x ∣₂ ∙ cong (λ z → SqRed⁺ 55 8 (SqRed⁺ 51 4 z)) xₚ) ∙ A.observe84)
        (cong (fst V.χv) (swap₄ iv ∣ x ∣₂ ∙ cong (SqRed⁺ 55 8)
          (cong (SqRed⁺ 51 4) xᵥ ∙ pres1 (snd (SqRed⁺Hom 51 4))) ∙ pres1 (snd (SqRed⁺Hom 55 8)))
          ∙ pres1 (snd V.χv))

  module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open ProbePlusMeasurements.On c e using (U⁺; character; project; reads⁺; bockstein)
    module At-map (Y : Pointed₀) (r : U⁺ →∙ Y) where
      χ : AbGroupHom (H Y 63) Scalars
      χ = compGroupHom (coHomHom∙ 63 r) character
      abstract
        bock : (u : fst (H Y 62)) → fst χ (SqRed⁺ 62 1 u) ≡ false
        bock u = cong (fst character) (SqRed⁺-natural 62 1 r u) ∙ bockstein (coHomFun∙ 62 r u)
        live : (z : fst (H Y 51)) → coHomFun∙ 51 r z ≡ coHomFun∙ 51 project ∣ x ∣₂
          → fst χ (SqRed⁺ 53 10 (SqRed⁺ 51 2 z)) ≡ true
        live z p = cong (fst character) (swap r z ∙ cong (λ y → SqRed⁺ 53 10 (SqRed⁺ 51 2 y)) p
          ∙ sym (swap project ∣ x ∣₂)) ∙ reads⁺ (SqRed⁺ 53 10 (SqRed⁺ 51 2 ∣ x ∣₂)) ∙ detects

        live₄ : (z : fst (H Y 51)) → coHomFun∙ 51 r z ≡ coHomFun∙ 51 project ∣ x ∣₂
          → fst χ (SqRed⁺ 55 8 (SqRed⁺ 51 4 z)) ≡ true
        live₄ z p = cong (fst character) (swap₄ r z ∙ cong (λ y → SqRed⁺ 55 8 (SqRed⁺ 51 4 y)) p
          ∙ sym (swap₄ project ∣ x ∣₂)) ∙ reads⁺ (SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ x ∣₂)) ∙ detects₄

open IsGroupHom

open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion)
open import ProbeCalibratedBasis using (top; q₃)
open import TowerProbe using (G; x)
open import TowerProbeComparison using (module I)
open import ChosenProbe using (c; reads)
open import ProbeCalibratedReadings using (test)
open import ProbeComparisonProduct using (module Along)
import ProbeChosenIntegral as T₀
import ProbeCalibratedSpace
import ProbeComparisonRange as Range
import ProbeLowTrackCover
import ProbePlusComparison
import ProbePlus
import ProbeWideCharacter

import ProbeJointChoice
import ProbeSecondaryClass as S
import ProbeComparisonEntries as Entries
import FibreBoundaryNaturality as Natural
import ProbeRotationSpan as Span
private module Balance = ProbeRotationBalance using (module Over)
import ProbeRotationCriterion as Criterion

private
  open ProbePlus.On c reads using (U⁺; project)
  module A = ProbeCalibratedSpace.Using T₀.chosen
  module V = A.From U⁺ project using (D; W; f; to-X)
  module N = Natural.Over V.f using (module E; Boundary)
  module C = ProbeWideCharacter.On T₀.chosen T₀.at-zero
    using (agrees; balanced; character; equal54; kills)
  module D = ProbePlusComparison.On (c , reads)
  module P = Along 54 (26 , refl) {U⁺} {G} {I.Z} D.base Range.source Range.integral project using (onto)
  module M = Natural.Map (Natural.Square.natural V.f S.q (A.j ∘∙ V.to-X) q₃
    (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)) using (h; pulls)
  j = left-inclusion U⁺ I.Z
  module L = ProbeThirdMark.On.At-map c reads V.D j using (live₄; χ)
  module H₀ = AbGroupStr (snd (H U⁺ 51))
  z = coHomFun∙ {G = ℤ/2} 51 V.f ∣ q₃ ∣₂
  ψ = compGroupHom (SqRed⁺Hom {A = V.D} 55 8) L.χ

  abstract
    lift₀ : T.∥ Σ[ v ∈ fst (H V.W 53) ] N.Boundary 53 v top ∥₁
    lift₀ = T.map go S.exists
      where
      go : S.Family → Σ[ v ∈ fst (H V.W 53) ] N.Boundary 53 v top
      go (v , t , b , h) = coHomFun∙ 53 M.h v ,
        (cong (coHomFun∙ 54 N.E.evaluation)
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)) ∙ M.pulls 53 v S.top b)

    restrict : coHomFun∙ 51 j z ≡ coHomFun∙ 51 project ∣ x ∣₂
    restrict = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)
      ∙ cong₂ H₀._+_ (cong (coHomFun∙ 51 project) (snd T₀.chosen)) zero₀ ∙ H₀.+IdR _
      where
      zero₀ : SqRed⁺ 47 4 ∣ Entries.χ ∘∙ (V.to-X ∘∙ j) ∣₂ ≡ 0ₕ∙ 51
      zero₀ = cong (SqRed⁺ 47 4) (cong ∣_∣₂
        (constantPointed≡ (Entries.χ ∘∙ (V.to-X ∘∙ j)) (funExt λ _ → snd Entries.χ)))
        ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 47 4))

    live : fst ψ (coHomFun∙ 55 V.f Span.A) ≡ true
    live = cong (fst ψ) (SqRed⁺-natural 51 4 V.f ∣ q₃ ∣₂) ∙ L.live₄ z restrict

    onto : isSurjective (coHomHom∙ {G = ℤ/2} 54 V.to-X)
    onto = P.onto (ProbeLowTrackCover.On.onto54 c reads)

abstract
  all : (z : fst (H V.W 54)) → fst C.character (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡
    fst C.character (SqRed⁺ 54 5 z)
  all = Balance.Over.With.all V.f V.to-X (isConnectedSubtr 42 4 D.middle) ProbeJointChoice.connected
    onto test C.character C.agrees C.equal54
    (Criterion.Over.annihilates V.W C.character C.kills) ψ live lift₀ C.balanced

-- Reuse the detection of the missing primary column when choosing
-- simultaneous representatives of the two comparison classes.
module Ground where
  test₅₅ = ψ
  abstract
    marks : fst test₅₅ (coHomFun∙ 55 V.f Span.A) ≡ true
    marks = live
    cover : isSurjective (coHomHom∙ {G = ℤ/2} 54 V.to-X)
    cover = onto
