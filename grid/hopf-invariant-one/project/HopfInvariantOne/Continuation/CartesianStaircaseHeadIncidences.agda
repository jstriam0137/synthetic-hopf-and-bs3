{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianStaircaseHeadIncidences where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to lft; inr to rgt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutSwitchEquiv)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.StaircaseOuterIncidentRaw as Exterior
import HopfInvariantOne.Geometry.StaircaseInnerArmInitial as Initial
import HopfInvariantOne.Geometry.StaircaseInnerArmSuccessor as Successor
import HopfInvariantOne.Geometry.NaturalSmashStaircaseFirstSource as Formula
import HopfInvariantOne.Continuation.CartesianAttachmentProbe as Probe
import HopfInvariantOne.Continuation.CartesianStaircaseArmRestrictions as Arms
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Chart

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private module All = Cells.At F G f g

  module Base (i j : ℕ) where
    private
      r = j
      module R = All.Vertex 0 i j tt (lft tt)
      module L = All.Vertex 0 i j tt (rgt tt)
      module P = Probe.At (f i) (g r)
      e = pushoutSwitchEquiv {f = (idfun∙ (F (suc i)) ⋀→∙ g r) .fst} {g = (f i ⋀→∙ idfun∙ (G (suc r))) .fst}
      same : (x : typ P.L) → P.K.S.attachment .fst x ≡ R.attach .fst (e .fst x)
      same (inl _) = refl
      same (inr _) = refl
      same (push _ _) = refl
    module Source = P.On R.L.L R.attach e same
    private
      module VR = Exterior.Raw All.O.grid 0 i j
      module VL = Initial.At All.O.grid i j
      pr = VR.P.layer-projection 1 i j (lft tt)
      pl = VL.P.layer-projection 1 i j VL.k
      module KR = Formula.Component R.attach R.d R.l R.b R.square R.q pr
      module KL = Formula.Component L.attach L.d L.l L.b L.square L.q pl
      module MR = Arms.At.IncreaseRight (f i) (g (suc r)) (g r)
      module ML = Arms.At.IncreaseLeft (f (suc i)) (g r) (f i)
      obsR = (pr ∘∙ (R.q ∘∙ R.l)) .fst
      obsL = (pl ∘∙ (L.q ∘∙ L.l)) .fst
      rr = Chart.At.vertex (f i) (g (suc r))
      ll = Chart.At.vertex (f (suc i)) (g r)
      exterior : (z : P.X.Latch) → VR.enter (VR.collapse (Source.latch z)) ≡ MR.native z
      exterior (inl _) = refl
      exterior (inr _) = refl
      exterior (push (_ , _) _) = refl
      interior : (z : P.X.Latch) → VL.enter (VL.collapse (Source.latch z)) ≡ ML.native z
      interior (inl _) = refl
      interior (inr _) = refl
      interior (push (_ , _) _) = refl
    module Right = Source.Arm rr MR.into KR.K.projected obsR KR.restricts
      (λ z → VR.factor (Source.latch z) ∙ exterior z ∙ sym (MR.square z))
    module Left = Source.Arm ll ML.into KL.K.projected obsL KL.restricts
      (λ z → VL.projection (Source.latch z) ∙ interior z ∙ sym (ML.square z))

  module Next (n i j : ℕ) where
    private
      r = suc (n + j)
      module R = All.Vertex (suc n) i j (lft tt) (lft tt)
      module L = All.Vertex (suc n) i j (lft tt) (rgt (lft tt))
      module P = Probe.At (f i) (g r)
      e = pushoutSwitchEquiv {f = (idfun∙ (F (suc i)) ⋀→∙ g r) .fst} {g = (f i ⋀→∙ idfun∙ (G (suc r))) .fst}
      same : (x : typ P.L) → P.K.S.attachment .fst x ≡ R.attach .fst (e .fst x)
      same (inl _) = refl
      same (inr _) = refl
      same (push _ _) = refl
    module Source = P.On R.L.L R.attach e same
    private
      module VR = Exterior.Raw All.O.grid (suc n) i j
      module VL = Successor.At All.O.grid n i j
      pr = VR.P.layer-projection (suc (suc n)) i j (lft tt)
      pl = VL.P.layer-projection (suc (suc n)) i j VL.k
      module KR = Formula.Component R.attach R.d R.l R.b R.square R.q pr
      module KL = Formula.Component L.attach L.d L.l L.b L.square L.q pl
      module MR = Arms.At.IncreaseRight (f i) (g (suc r)) (g r)
      module ML = Arms.At.IncreaseLeft (f (suc i)) (g r) (f i)
      obsR = (pr ∘∙ (R.q ∘∙ R.l)) .fst
      obsL = (pl ∘∙ (L.q ∘∙ L.l)) .fst
      rr = Chart.At.vertex (f i) (g (suc r))
      ll = Chart.At.vertex (f (suc i)) (g r)
      exterior : (z : P.X.Latch) → VR.enter (VR.collapse (Source.latch z)) ≡ MR.native z
      exterior (inl _) = refl
      exterior (inr _) = refl
      exterior (push (_ , _) _) = refl
      interior : (z : P.X.Latch) → VL.enter (VL.collapse (Source.latch z)) ≡ ML.native z
      interior (inl _) = refl
      interior (inr _) = refl
      interior (push (_ , _) _) = refl
    module Right = Source.Arm rr MR.into KR.K.projected obsR KR.restricts
      (λ z → VR.factor (Source.latch z) ∙ exterior z ∙ sym (MR.square z))
    module Left = Source.Arm ll ML.into KL.K.projected obsL KL.restricts
      (λ z → VL.projection (Source.latch z) ∙ interior z ∙ sym (ML.square z))
