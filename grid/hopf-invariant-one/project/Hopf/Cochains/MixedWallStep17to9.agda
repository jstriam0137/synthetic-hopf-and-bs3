{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.MixedWallStep17to9 where

-- Actual stage17 wall charts are observed through restriction, stage9
-- truncation, and coefficient postcomposition.  The receiving chart is
-- built at stage9 directly; no stage17 coefficient-post tower is needed.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp.Base
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.SuspensionDescent using (constantFunction; suspensionDataIso)
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart; onConstants)
open import Hopf.Homotopy.RetractHomotopyNormalization
open import Hopf.Foundations.MapSquarePasting using (liftEquivalencePath)
import Hopf.Foundations.OpaquePathComposition as Path
import Hopf.Foundations.NormalizedMarkedComparison as Normalize
import Hopf.Cochains.InverseChartEvaluation as Inverse
import Hopf.Geometry.WallSections17 as Sections
import Hopf.Geometry.WallSections9 as Sections9
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Geometry.WallSectionPoles17 as Stages
import Hopf.Geometry.WallSectionPoles9 as Stages9
import Hopf.Cochains.MixedSectionSpan17to9 as Spans
import Hopf.Cochains.MixedReferenceSpan17to9 as References

wallDecision17 : (n : ℕ) → WallSphere n ⊎ (WallSphere n → Empty.⊥)
wallDecision17 zero = inr (λ x → x)
wallDecision17 (suc n) = inl north

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module S = Sections.Construction Cell proper inclusive weaken reflexive rank
    using (module W; module Target)
  module S9 = Sections9.Construction Cell proper inclusive weaken reflexive rank
    using (module Target)
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; Cochain9; res17; res9)
  module W = S.W
  module Stage = Stages.Construction Cell proper inclusive weaken reflexive rank
    using (module Target)
  module Stage9 = Stages9.Construction Cell proper inclusive weaken reflexive rank
    using (module Target)
  module SpanBase = Spans.Construction Cell proper inclusive weaken reflexive rank
    using (module Coefficients)
  module ReferenceBase = References.Construction Cell proper inclusive weaken reflexive rank
    using (module Coefficients)
  open W

  module Coefficients (X Y : Type ℓ) (h : X → Y) (oldAmbient newAmbient : Region)
    (ambientIn : Inclusion newAmbient oldAmbient) (P Q LoopType : Type ℓ)
    (loops : UniformLoops Q LoopType) (a : P → Q)
    (rho : P → C.Cochain17 (holds oldAmbient) X)
    (sigma : Q → C.Cochain9 (holds newAmbient) Y)
    (beta : (p : P) → Spans.Construction.Coefficients.after
      Cell proper inclusive weaken reflexive rank X Y h
      (holds newAmbient) (C.res17 ambientIn (rho p)) ≡ sigma (a p)) where

    module T = S.Target X using (Sec; clipped; module Coefficients)
    module TY = S9.Target Y using (Sec; emptyWalls; module Coefficients)
    module CX = T.Coefficients oldAmbient P rho
      using (CoefficientRoom; wallModel; wallReference)
    module CY = TY.Coefficients newAmbient Q sigma
      using (CoefficientRoom; wallModel; wallReference)
    module SX = Stage.Target X oldAmbient P rho
      using (module Step)
    module SY = Stage9.Target Y newAmbient Q sigma
      using (module Step)
    module SpanX = SpanBase.Coefficients X Y h
      using (after; module Span)
    module ReferenceX = ReferenceBase.Coefficients X Y h using (module Span)
    after : (U : Cell → Type ℓ) → C.Cochain17 U X → C.Cochain9 U Y
    after = SpanX.after

    module Step (f : FacetPair) (fs : List FacetPair) (b c : Region)
      (jb : Inclusion b oldAmbient) (jc : Inclusion c newAmbient) (j : Inclusion c b)
      (hb : AllClips CX.CoefficientRoom fs b)
      (hp : AllClips CX.CoefficientRoom fs (clip b (positive f)))
      (hn : AllClips CX.CoefficientRoom fs (clip b (negative f)))
      (kb : AllClips CY.CoefficientRoom fs c)
      (kp : AllClips CY.CoefficientRoom fs (clip c (positive f)))
      (kn : AllClips CY.CoefficientRoom fs (clip c (negative f)))
      (g : Susp (WallSphere (length fs)) → P) where
      module B = SX.Step f fs b jb hb hp hn
        using (model; previous; modelStep; module D)
      module K = SY.Step f fs c jc kb kp kn
        using (model; previous; modelStep; module D)
      module Reference = ReferenceX.Span
        (walls (f ∷ fs) b) (positive-step fs b f)
        (clip b (negative f)) (walls fs (clip b (negative f)))
        (walls (f ∷ fs) c) (positive-step fs c f)
        (clip c (negative f)) (walls fs (clip c (negative f)))
        (negative-cover fs b f) (negative-cover fs c f)
        (T.clipped j (wall-support (f ∷ fs)))
        (T.clipped j (union (wall-support fs) (positive f)))
        (T.clipped j (negative f))
        (T.clipped (T.clipped j (negative f)) (wall-support fs))
      module Span = Reference.S

      sourceValue : T.Sec (walls (f ∷ fs) b)
      sourceValue = equivFun (chart B.model) g
      targetValue : TY.Sec (walls (f ∷ fs) c)
      targetValue = equivFun (chart K.model) (a ∘ g)

      sourceMarks : Span.MX.Marks (WallSphere (length fs)) P
      Span.MX.reference sourceMarks p = Span.readX (CX.wallReference (f ∷ fs) b jb p)
      Span.MX.equator sourceMarks = equivFun (chart B.previous)
      Span.MX.constant sourceMarks = onConstants B.previous

      targetMarks : Span.MY.Marks (WallSphere (length fs)) Q
      Span.MY.reference targetMarks p = Span.readY (CY.wallReference (f ∷ fs) c jc p)
      Span.MY.equator targetMarks = equivFun (chart K.previous)
      Span.MY.constant targetMarks = onConstants K.previous

      before : Span.MY.Marks (WallSphere (length fs)) P
      before = Span.imageMarks sourceMarks

      module ReferenceComparison = Reference.References oldAmbient newAmbient ambientIn
        (λ p u → jb p (fst u)) (λ p u → jc p (fst u))
        using (source; target; referencePath)

      SourceCone TargetCone : Type ℓ
      SourceCone = Pullback Span.Restrict.lb Span.Restrict.rb
      TargetCone = Pullback Span.Finish.lbY Span.Finish.rbY

      abstract
        sourceReferenceReadback : (p : P) → Span.MX.reference sourceMarks p ≡
          ReferenceComparison.source (rho p)
        sourceReferenceReadback p = refl

        targetReferenceReadback : (q : Q) → ReferenceComparison.target (sigma q) ≡
          Span.MY.reference targetMarks q
        targetReferenceReadback q = refl

      ends : (p : P) → Span.MY.reference before p ≡ Span.MY.reference targetMarks (a p)
      ends p = Path.concatenate TargetCone
        (Span.MY.reference before p) (ReferenceComparison.target (sigma (a p)))
        (Span.MY.reference targetMarks (a p))
        (Path.mapThen SourceCone TargetCone Span.mapCone
          (Span.MX.reference sourceMarks p) (ReferenceComparison.source (rho p))
          (ReferenceComparison.target (sigma (a p)))
          (sourceReferenceReadback p)
          (ReferenceComparison.referencePath (rho p) (sigma (a p)) (beta p)))
        (targetReferenceReadback (a p))

      module GivenTail
        (tail : (t : WallSphere (length fs) → P) →
          Span.MY.equator before t ≡ Span.MY.equator targetMarks (a ∘ t)) where

        normalizedReadback = Normalize.normalizedStage {ℓ = ℓ}
          (TY.Sec (positive-step fs c f)) (TY.Sec (clip c (negative f)))
          (TY.Sec (walls fs (clip c (negative f)))) (WallSphere (length fs))
          P Q LoopType Span.Finish.lbY Span.Finish.rbY before targetMarks a ends
          (wallDecision17 (length fs)) loops (chart K.previous) tail g

        abstract
          sourceReaderEquation : Span.readX ≡ equivFun B.D.pullbackChart
          sourceReaderEquation = refl

          sourceModelEquation : equivFun (chart B.model) ≡
            (invEq B.D.pullbackChart ∘ Span.MX.readMarks sourceMarks)
          sourceModelEquation = refl

          targetReaderEquation : Span.readY ≡ equivFun K.D.pullbackChart
          targetReaderEquation = refl

          targetModelEquation : equivFun (chart K.model) ≡
            (invEq K.D.pullbackChart ∘ Span.MY.readMarks targetMarks)
          targetModelEquation = refl

        sourceReadback = Inverse.readInverse
          (T.Sec (walls (f ∷ fs) b)) SourceCone (Susp (WallSphere (length fs)) → P)
          Span.readX (equivFun (chart B.model)) (Span.MX.readMarks sourceMarks)
          B.D.pullbackChart sourceReaderEquation sourceModelEquation g

        targetReadback = Inverse.readInverse
          (TY.Sec (walls (f ∷ fs) c)) TargetCone (Susp (WallSphere (length fs)) → Q)
          Span.readY (equivFun (chart K.model)) (Span.MY.readMarks targetMarks)
          K.D.pullbackChart targetReaderEquation targetModelEquation (a ∘ g)

        coneEquality : Span.readY (Span.restrictU sourceValue) ≡ Span.readY targetValue
        coneEquality = Path.concatenateThree TargetCone
          first second third last (sym (Span.restrictionSquare sourceValue))
          (Path.mapPath SourceCone TargetCone Span.mapCone
            (Span.readX sourceValue) (Span.MX.readMarks sourceMarks g) sourceReadback)
          (Path.concatenateThree TargetCone third fourth fifth last
            (Span.imageReads sourceMarks g) normalizedReadback (sym targetReadback))
          where
          first second third fourth fifth last : TargetCone
          first = Span.readY (Span.restrictU sourceValue)
          second = Span.mapCone (Span.readX sourceValue)
          third = Span.mapCone (Span.MX.readMarks sourceMarks g)
          fourth = Span.MY.readMarks before g
          fifth = Span.MY.readMarks targetMarks (a ∘ g)
          last = Span.readY targetValue

        abstract
          result : Span.restrictU sourceValue ≡ targetValue
          result = liftEquivalencePath
            {A = TY.Sec (walls (f ∷ fs) c)}
            {B = Pullback Span.Finish.lbY Span.Finish.rbY}
            Span.readYEquiv (Span.restrictU sourceValue) targetValue coneEquality
