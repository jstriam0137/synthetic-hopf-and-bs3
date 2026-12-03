{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OneLoopFiberObservationEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (isEquiv; compEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import HopfInvariantOne.Geometry.CoherentCofiberCounit as C
import HopfInvariantOne.Geometry.CoherentCofiberConnecting as Strict
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.RawLoopedFiberCoordinate as Raw
import HopfInvariantOne.Geometry.RelativeLoopSquareNaturality as Pair
import HopfInvariantOne.Serre.FiberSquareEquivalence as FiberEq
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L

module Fiber {Y P : Pointed₀} (q : Y →∙ P) where
  F = fiber∙ q
  inclusion : F →∙ Y
  inclusion = fst , refl
  null : q ∘∙ inclusion ≡ const∙ F P
  null i .fst a = a .snd i
  null i .snd j = hcomp (λ k → λ { (i = i0) → lUnit (q .snd) k j ; (i = i1) → pt P
    ; (j = i0) → q .snd i ; (j = i1) → pt P }) (q .snd (i ∨ j))
  extension = L.iterated-extension 1 inclusion q null
  score : fiber∙ (Ω→ inclusion) →∙ Ω (Ω P)
  score = Ω→ extension ∘∙ CG.Cogap.relative-loop (Ω→ inclusion)

module StrictValue (Y : Pointed₀) (P : Type₀) (h : typ Y → P) where
  private
    P₀ : Pointed₀
    P₀ = P , h (pt Y)
    q : Y →∙ P₀
    q = h , refl
    module F = Fiber q using (F; inclusion; null; score; extension)
    f = F.inclusion
    module Z = C.StrictArrow F.F (typ Y) (f .fst) using (loop-comparison)
    module V = C.RawCone (pt F.F) (f .fst) (pt P₀) h (λ z → sym (z .snd)) using (loop-cone∙)
    raw : Ω F.F →∙ Ω Y
    raw = cong fst , refl
    eq : idfun∙ (Ω Y) ∘∙ Ω→ f ≡ raw ∘∙ idfun∙ (Ω F.F)
    eq i .fst v = rUnit (cong fst v) (~ i)
    eq i .snd = (λ j → rUnit (refl {x = pt Y}) (~ (i ∨ j))) ∙ refl
    module M = Pair.At (Ω→ f) raw (idfun∙ (Ω F.F)) (idfun∙ (Ω Y)) eq using (module T; module P; module R; square)
    native : F.extension ≡ V.loop-cone∙ ∘∙ Z.loop-comparison
    native = L.OneStep.looped-extension-computation f q F.null
      ∙ cong (λ datum → C.CounitData.loop-extension datum q F.null) (Strict.coherentCounit-refl F.F (typ Y) (f .fst))
    comparison : F.score ≡ (Ω→ V.loop-cone∙ ∘∙ M.R.relative-loop) ∘∙ M.T.on-fiber
    comparison = cong (λ w → Ω→ w ∘∙ M.P.relative-loop) native
      ∙ cong (_∘∙ M.P.relative-loop) (Ω→∘∙ V.loop-cone∙ Z.loop-comparison)
      ∙ ∘∙-assoc (Ω→ V.loop-cone∙) (Ω→ Z.loop-comparison) M.P.relative-loop
      ∙ cong (Ω→ V.loop-cone∙ ∘∙_) M.square
      ∙ sym (∘∙-assoc (Ω→ V.loop-cone∙) M.R.relative-loop M.T.on-fiber)
  chart = M.T.on-fiber
  chart-equiv = FiberEq.Construction.equivalence (Ω→ f) raw (idEquiv∙ (Ω F.F)) (idEquiv∙ (Ω Y)) eq
  abstract
    coordinate : (x : typ (fiber∙ (Ω→ f))) → F.score .fst x ≡ (Ω→ V.loop-cone∙ ∘∙ M.R.relative-loop) .fst (chart .fst x)
    coordinate x = cong (λ m → m .fst x) comparison
    complete : isEquiv (F.score .fst)
    complete = subst isEquiv (sym (cong fst comparison)) (compEquiv
      (FiberEq.Construction.equivalence (Ω→ f) raw (idEquiv∙ (Ω F.F)) (idEquiv∙ (Ω Y)) eq .fst)
      ((Ω→ V.loop-cone∙ ∘∙ M.R.relative-loop) .fst , Raw.At.score-is-equiv Y P h) .snd)

complete : {Y P : Pointed₀} (q : Y →∙ P) → isEquiv (Fiber.score q .fst)
complete {Y} {P} = →∙J (λ p q → isEquiv (Fiber.score {Y = Y} {P = typ P , p} q .fst)) (StrictValue.complete Y (typ P))
