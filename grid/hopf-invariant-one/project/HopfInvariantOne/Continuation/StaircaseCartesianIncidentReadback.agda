{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseCartesianIncidentReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to first; inr to later)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Continuation.CartesianStaircaseArmRestrictions as Arms
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.NaturalSmashStaircaseFirstSource as Formula
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.StaircaseOuterIncidentRaw as Exterior
import HopfInvariantOne.Geometry.StaircaseInnerArmSuccessor as Successor
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Cart
import HopfInvariantOne.Continuation.CartesianStaircaseHeadIncidences as Two
import HopfInvariantOne.Continuation.CartesianLoopIncidenceChart as Loop
import HopfInvariantOne.Continuation.CartesianIncidentReadback as Read
import HopfInvariantOne.Continuation.CurriedSphericalLoopCalibration as Coeff
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j d : ℕ) where
  private module All = Cells.At F G f g
  module K = Two.At.Next F G f g n i j using (module Source; module Right; module Left)
  private
    r = suc (n + j)
    e = ≃∙map (Coeff.step d)
    module I = Loop.At (e .fst) (e .snd) (f i .fst) (g r .fst)
    module S = LES.Suspension ℤ/2 d using (up)
    cell = Slot.At.cell F G f g
    module V = Cart.At (f i) (g r) using (module X)
    module Y = Cart.At (f i) (g (suc r)) using (module X; vertex)
    module W = Cart.At (f (suc i)) (g r) using (module X; vertex)
    module R = All.Vertex (suc n) i j (first tt) (first tt)
    module L = All.Vertex (suc n) i j (first tt) (later (first tt))
    module VR = Exterior.Raw All.O.grid (suc n) i j using (module P)
    module VL = Successor.At All.O.grid n i j using (module P; k)
    pr = VR.P.layer-projection (suc (suc n)) i j (first tt)
    pl = VL.P.layer-projection (suc (suc n)) i j VL.k
    module KR = Formula.Component R.attach R.d R.l R.b R.square R.q pr using (module K)
    module KL = Formula.Component L.attach L.d L.l L.b L.square L.q pl using (module K)
    s = V.X.equivalence
    back = ≃∙map (invEquiv∙ s)
  project-right = KR.K.projected
  project-left = KL.K.projected
  source = K.Source.probe ∘∙ back
  private
    module AR = Arms.At.IncreaseRight (f i) (g (suc r)) (g r)
    module AL = Arms.At.IncreaseLeft (f (suc i)) (g r) (f i)
    δ = Cof.connecting∙ I.I.X.attach
    cr : (u : I.I.X.Latch) → AR.into u ≡ I.I.Right.into (g (suc r) .fst) u
    cr (inl _) = refl
    cr (inr _) = refl
    cr (push _ _) = refl
    cl : (u : I.I.X.Latch) → AL.into u ≡ I.I.Left.into (f (suc i) .fst) u
    cl (inl _) = refl
    cl (inr _) = refl
    cl (push _ _) = refl
    er = cong (λ u → suspFun∙ (Y.vertex .fst) ∘∙ (suspFun∙ u ∘∙ δ)) (funExt cr)
    el = cong (λ u → suspFun∙ (W.vertex .fst) ∘∙ (suspFun∙ u ∘∙ δ)) (funExt cl)
    module DR = Read.At d s Y.X.equivalence Y.vertex (I.I.Right.boundary (g (suc r) .fst))
      (project-right ∘∙ K.Source.probe) (K.Right.restricts ∙ er) (I.Right.differential (g (suc r) .fst))
    module DL = Read.At d s W.X.equivalence W.vertex (I.I.Left.boundary (f (suc i) .fst))
      (project-left ∘∙ K.Source.probe) (K.Left.restricts ∙ el) (I.Left.differential (f (suc i) .fst))
  abstract
    right : (z : coHomRed d ℤ/2 _) → coHomFun∙ (suc d) (project-right ∘∙ source) (S.up .fst z) ≡
      ST.map (I.Right.differential (g (suc r) .fst)) (coHomFun∙ d (cell i (suc r)) z)
    right z = cong (λ h → coHomFun∙ (suc d) h (S.up .fst z)) (sym (∘∙-assoc project-right K.Source.probe back))
      ∙ DR.On.read (I.Right.square (g (suc r) .fst)) z
    left : (z : coHomRed d ℤ/2 _) → coHomFun∙ (suc d) (project-left ∘∙ source) (S.up .fst z) ≡
      ST.map (I.Left.differential (f (suc i) .fst)) (coHomFun∙ d (cell (suc i) r) z)
    left z = cong (λ h → coHomFun∙ (suc d) h (S.up .fst z)) (sym (∘∙-assoc project-left K.Source.probe back))
      ∙ DL.On.read (I.Left.square (f (suc i) .fst)) z
