{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictArrowLoopRelativeScore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Cubical.Homotopy.Group.LES as LES
import HopfInvariantOne.Geometry.CoherentCofiberCounit as C
import HopfInvariantOne.Geometry.CoherentCofiberConnecting as Strict
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.RelativeLoopSquareNaturality as Nat
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.RawArrowSquareNaturality as R
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.RelativeLoopShift as Pin

private
  adjust : {A B : Pointed₀} (f g : A →∙ B) (e : f ≡ g) (x : typ A) (p : f .fst x ≡ pt B) →
    F.ArrowPath.on-fiber f g e .fst (x , p) ≡ (x , sym (λ i → e i .fst x) ∙ p)
  adjust {A} {B} f g e = J (λ g e → (x : typ A) (p : f .fst x ≡ pt B) →
    F.ArrowPath.on-fiber f g e .fst (x , p) ≡ (x , sym (λ i → e i .fst x) ∙ p))
    (λ x p → cong (λ h → h .fst (x , p)) (R.pointed-transport-refl (fiber∙ f)) ∙ cong (x ,_) (lUnit p)) e

module At (A : Pointed₀) (B : Type₀) (f : typ A → B) where
  B₀ : Pointed₀
  B₀ = B , f (pt A)
  p : A →∙ B₀
  p = f , refl
  raw : Ω A →∙ Ω B₀
  raw = cong f , refl
  eq : idfun∙ (Ω B₀) ∘∙ Ω→ p ≡ raw ∘∙ idfun∙ (Ω A)
  eq i .fst v = rUnit (cong f v) (~ i)
  eq i .snd = (λ j → rUnit (refl {x = pt B₀}) (~ (i ∨ j))) ∙ refl
  module M = Nat.At (Ω→ p) raw (idfun∙ (Ω A)) (idfun∙ (Ω B₀)) eq using (module P; module R; module T; square)
  chart = M.T.on-fiber
  native = Iso.fun (LES.ΩFibreIso p)
  back = ≃∙map (Pin.fiber-loop-equivalence 1 p)
  formula : typ (Ω (fiber∙ p)) → typ (fiber∙ raw)
  formula z .fst = cong fst z
  formula z .snd = rUnit (cong f (cong fst z)) ∙ (LES.→∙∙lCancel (cong f (cong fst z)) refl (cong snd z) ∙ refl)
  abstract
    on-loop : (z : typ (Ω (fiber∙ p))) → chart .fst (native z) ≡ formula z
    on-loop z = cong (F.pre-fiber raw (idfun∙ (Ω A)) .fst) (adjust (idfun∙ (Ω B₀) ∘∙ Ω→ p)
      (raw ∘∙ idfun∙ (Ω A)) eq (native z .fst) (native z .snd ∙ refl))
    back-on-loop : (z : typ (Ω (fiber∙ p))) → back .fst (native z) ≡ z
    back-on-loop z = cong (λ u → u .fst (Iso.inv (LES.ΩFibreIso p) (native z))) (E.loop-identity (fiber∙ p)) ∙ Iso.ret (LES.ΩFibreIso p) z
  module Cone {P : Pointed₀} (q : B₀ →∙ P) (h : q ∘∙ p ≡ const∙ A P) where
    private
      module Z = C.StrictArrow A B f using (loop-comparison)
      module V = C.RawCone (pt A) f (pt P) (q .fst) (λ a i → h (~ i) .fst a) using (loop-cone∙)
    extension = L.iterated-extension 1 p q h
    score = Ω→ extension ∘∙ M.P.relative-loop
    raw-score = Ω→ V.loop-cone∙ ∘∙ M.R.relative-loop
    private
      coefficient : extension ≡ V.loop-cone∙ ∘∙ Z.loop-comparison
      coefficient = L.OneStep.looped-extension-computation p q h
        ∙ cong (λ datum → C.CounitData.loop-extension datum q h) (Strict.coherentCounit-refl A B f)
    abstract
      comparison : score ≡ raw-score ∘∙ chart
      comparison = cong (λ w → Ω→ w ∘∙ M.P.relative-loop) coefficient
        ∙ cong (_∘∙ M.P.relative-loop) (Ω→∘∙ V.loop-cone∙ Z.loop-comparison)
        ∙ ∘∙-assoc (Ω→ V.loop-cone∙) (Ω→ Z.loop-comparison) M.P.relative-loop
        ∙ cong (Ω→ V.loop-cone∙ ∘∙_) M.square
        ∙ sym (∘∙-assoc (Ω→ V.loop-cone∙) M.R.relative-loop chart)
      computes : (z : typ (Ω (fiber∙ p))) → score .fst (native z) ≡ raw-score .fst (formula z)
      computes z = cong (λ m → m .fst (native z)) comparison ∙ cong (raw-score .fst) (on-loop z)
