{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.MixedWallNaturality17to9 where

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
import Hopf.Geometry.WallSections17 as Sections
import Hopf.Geometry.WallSections9 as Sections9
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Geometry.WallSectionPoles17 as Stages
import Hopf.Geometry.WallSectionPoles9 as Stages9
import Hopf.Cochains.MixedSectionSpan17to9 as Spans
import Hopf.Cochains.MixedReferenceSpan17to9 as References
import Hopf.Cochains.MixedWallStep17to9 as StepProofs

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

    module Prove = StepProofs.Construction.Coefficients
      Cell proper inclusive weaken reflexive rank X Y h oldAmbient newAmbient
      ambientIn P Q LoopType loops a rho sigma beta using (module Step)

    abstract
      wallRestriction : (fs : List FacetPair) (b c : Region)
        (jb : Inclusion b oldAmbient) (jc : Inclusion c newAmbient) (j : Inclusion c b)
        (readyX : AllClips CX.CoefficientRoom fs b)
        (readyY : AllClips CY.CoefficientRoom fs c)
        (g : WallSphere (length fs) → P) →
        after (holds (walls fs c)) (C.res17 (T.clipped j (wall-support fs))
          (equivFun (chart (CX.wallModel fs b jb readyX)) g)) ≡
        equivFun (chart (CY.wallModel fs c jc readyY)) (a ∘ g)
      wallRestriction [] b c jb jc j readyX readyY g =
        isContr→isProp (TY.emptyWalls c) _ _
      wallRestriction (f ∷ fs) b c jb jc j (clips-step hb hp hn) (clips-step kb kp kn) g =
        Step.GivenTail.result
          (wallRestriction fs (clip b (negative f)) (clip c (negative f))
            (λ p u → jb p (fst u)) (λ p u → jc p (fst u))
            (T.clipped j (negative f)) hn kn)
        where
        module Step = Prove.Step f fs b c jb jc j hb hp hn kb kp kn g
