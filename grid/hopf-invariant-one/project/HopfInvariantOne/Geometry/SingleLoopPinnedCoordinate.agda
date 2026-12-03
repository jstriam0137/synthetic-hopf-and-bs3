{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SingleLoopPinnedCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Cubical.Homotopy.Group.LES as LES
import HopfInvariantOne.Geometry.CoherentCofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.StrictLoopFiberAxis as Axis
import HopfInvariantOne.Geometry.RawLoopedFiberCoordinate as Raw
import HopfInvariantOne.Geometry.OneLoopFiberObservationEquivalence as Native
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as High
import HopfInvariantOne.Geometry.RelativeLoopShift as Shift
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as EM

module Pair {Y B : Pointed₀} (q : Y →∙ B) where
  module N = Native.Fiber q using (inclusion; score)
  module H = High.Evaluation q using (evaluation; relative-loop)
  p = N.inclusion
  back = ≃∙map (Shift.fiber-loop-equivalence 1 p)
  upper = Ω→ H.evaluation ∘∙ H.relative-loop
  flip : Ω (Ω B) →∙ Ω (Ω B)
  flip = flipSquare , refl
  Identity = N.score ≡ flip ∘∙ (Ω→ upper ∘∙ back)

module StrictValue (Y : Pointed₀) (P : Type₀) (h : typ Y → P) where
  private
    B : Pointed₀
    B = P , h (pt Y)
    q : Y →∙ B
    q = h , refl
    module T = Pair q using (p; back; upper; flip; module N; Identity)
    module H = High.Evaluation q using (evaluation-on-representative)
    module N = Native.StrictValue Y P h using (chart; chart-equiv; coordinate)
    module R = Raw.At Y P h using (axis; axis-is-equiv; reads)
    module A = Axis.At Y P h using (F₀; raw; high-axis; native-axis; native-to-raw)
    D = Ω (Ω B)
    E = fiber∙ (Ω→ T.p)
    raw : typ D ≃ typ (fiber∙ A.raw)
    raw = R.axis , R.axis-is-equiv
    module C₁ = C.RawCone (pt A.F₀) (T.p .fst) (pt B) h (λ z → sym (z .snd)) using (loop-cone∙)
    raw-read : typ (fiber∙ A.raw) → typ D
    raw-read = (Ω→ C₁.loop-cone∙ ∘∙ CG.Cogap.relative-loop A.raw) .fst
    pick : typ E → typ D
    pick x = invEq raw (N.chart .fst x)
    reconstruct : (x : typ E) → A.native-axis (pick x) ≡ x
    reconstruct x = sym (retEq (N.chart-equiv .fst) (A.native-axis (pick x)))
      ∙ cong (invEq (N.chart-equiv .fst)) (A.native-to-raw (pick x) ∙ secEq raw (N.chart .fst x))
      ∙ retEq (N.chart-equiv .fst) x
    low : (v : typ D) → T.N.score .fst (A.native-axis v) ≡ sym (flipSquare v)
    low v = N.coordinate (A.native-axis v) ∙ cong raw-read (A.native-to-raw v) ∙ R.reads v
    pinned : (v : typ D) → T.back .fst (A.native-axis v) ≡ A.high-axis v
    pinned v = cong (λ u → u .fst (Iso.inv (LES.ΩFibreIso T.p) (A.native-axis v))) (EM.loop-identity (fiber∙ T.p))
      ∙ Iso.ret (LES.ΩFibreIso T.p) (A.high-axis v)
    axis : Ω B →∙ fiber∙ T.p
    axis .fst u = (pt Y , u) , refl
    axis .snd = refl
    neg : Ω B →∙ Ω B
    neg = sym , refl
    high : T.upper ∘∙ axis ≡ neg
    high = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ u → H.evaluation-on-representative (axis .fst u)
      ∙ cong (sym u ∙_) (sym (rUnit refl)) ∙ sym (rUnit (sym u)))
    on-high : (v : typ D) → Ω→ T.upper .fst (A.high-axis v) ≡ cong sym v
    on-high v = cong (Ω→ T.upper .fst) (rUnit (A.high-axis v))
      ∙ cong (λ m → m .fst v) (sym (Ω→∘∙ T.upper axis) ∙ cong Ω→ high)
      ∙ sym (rUnit (cong sym v))
    result : (v : typ D) → T.N.score .fst (A.native-axis v) ≡ (T.flip ∘∙ (Ω→ T.upper ∘∙ T.back)) .fst (A.native-axis v)
    result v = low v ∙ sym (cong flipSquare (cong (Ω→ T.upper .fst) (pinned v) ∙ on-high v))
  abstract
    comparison : T.Identity
    comparison = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      sym (cong (T.N.score .fst) (reconstruct x)) ∙ result (pick x)
      ∙ cong ((T.flip ∘∙ (Ω→ T.upper ∘∙ T.back)) .fst) (reconstruct x))

comparison : {Y P : Pointed₀} (q : Y →∙ P) → Pair.Identity q
comparison {Y} {P} = →∙J (λ p q → Pair.Identity {Y = Y} {B = typ P , p} q) (StrictValue.comparison Y (typ P))
