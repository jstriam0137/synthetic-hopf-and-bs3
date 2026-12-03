{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.RelativeAmbientEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HopfInvariantOne.Geometry.SuspensionEvaluation using (homotopy-suspension; suspension-evaluation)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.RelativeConnectingCompatibility as Puppe
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D

private
  evaluation-pull : {X Y : Pointed₀} (n : ℕ) (k : X →∙ Y) (u : coHomRed (2 + n) ℤ/2 Y) (x : πAb n X .fst) →
    E.Evaluation.evaluate ℤ/2 n (coHomFun∙ (2 + n) k u) .fst x ≡
    E.Evaluation.evaluate ℤ/2 n u .fst (πAbMap n k .fst x)
  evaluation-pull {X} {Y} n k u x =
    cong (λ (h : AbGroupHom (πAb n X) ℤ/2) → h .fst x) (E.Evaluation.evaluate-natural ℤ/2 n {X = X} {Y = Y} k u)

private
  module QuotientTest (C B R : AbGroup ℓ-zero) (q : AbGroupHom C B) (ev : AbGroupHom C R) where
    private
      module G = AbGroupStr (C .snd)
      module K = AbGroupStr (B .snd)
      module V = AbGroupStr (R .snd)
    descend : ((t : C .fst) → q .fst t ≡ K.0g → ev .fst t ≡ V.0g) →
      (u v : C .fst) → q .fst u ≡ q .fst v → ev .fst u ≡ ev .fst v
    descend kill u v same = sym (V.+IdR a) ∙ cong (a V.+_) (sym (V.+InvL b))
      ∙ V.+Assoc a (V.- b) b ∙ cong (λ c → c V.+ b) difference ∙ V.+IdL b
      where
      a = ev .fst u
      b = ev .fst v
      t = u G.+ (G.- v)
      in-kernel : q .fst t ≡ K.0g
      in-kernel = IsGroupHom.pres· (q .snd) u (G.- v)
        ∙ cong₂ K._+_ same (IsGroupHom.presinv (q .snd) v) ∙ K.+InvR _
      difference : a V.+ (V.- b) ≡ V.0g
      difference = cong (a V.+_) (sym (IsGroupHom.presinv (ev .snd) v))
        ∙ sym (IsGroupHom.pres· (ev .snd) u (G.- v)) ∙ kill t in-kernel

module At {A B : Pointed₀} (f : A →∙ B) (n : ℕ) where
  private
    d = 2 + n
    module C = PointedArrow f using (Cofiber; quotient)
    module P = Puppe.Compatibility f
    module V = LES.Sequence f ℤ/2 d using (connecting; kernel-quotient-image-connecting)
    module S = LES.Suspension ℤ/2 d using (up)
    module M (k : ℕ) = E.Evaluation ℤ/2 k using (evaluate; evaluate-natural)
    module R = AbGroupStr (ℤ/2 .snd)
    H : Pointed₀ → AbGroup ℓ-zero
    H = coHomRedGr (suc d) ℤ/2
    module G = AbGroupStr (H C.Cofiber .snd)
    module K = AbGroupStr (H B .snd)
    δ = connecting∙ (f .fst)
    quotient = coHomHom∙ {G = ℤ/2} (suc d) C.quotient

  module On (x : πAb n (fiber∙ f) .fst) where
    absolute = πAbMap n (Fiber.projection f) .fst x
    private
      x′ = D.relative-to-cofiber n f .fst x
      ev : AbGroupHom (H C.Cofiber) ℤ/2
      ev = Linear.Pairing.evaluate-cohom-hom (suc n) {X = C.Cofiber} x′
      δx : πAbMap (suc n) δ .fst x′ ≡ homotopy-suspension n A .fst absolute
      δx = sym (loop-shift-natural-point n δ (πAbMap n P.C.relative-loop .fst x))
        ∙ cong (homotopy-loop-shift-one n (Susp∙ (typ A)) .fst .fst)
            (cong (λ h → h .fst x) (P.connecting-homotopy-square n))

    abstract
      connecting : (z : coHomRed d ℤ/2 A) → ev .fst (V.connecting .fst z) ≡ M.evaluate n z .fst absolute
      connecting z = evaluation-pull (suc n) δ (S.up {A = A} .fst z) x′
        ∙ cong (M.evaluate (suc n) {X = Susp∙ (typ A)} (S.up {A = A} .fst z) .fst) δx
        ∙ suspension-evaluation {X = A} n z absolute

    Vanishes = (z : coHomRed d ℤ/2 A) → M.evaluate n z .fst absolute ≡ R.0g

    private
      kernel : Vanishes → (t : H C.Cofiber .fst) → quotient .fst t ≡ K.0g → ev .fst t ≡ R.0g
      kernel vanish t in-kernel = PT.rec (R.is-set _ _) (λ { (z , eq) →
        cong (ev .fst) (sym eq) ∙ connecting z ∙ vanish z })
        (V.kernel-quotient-image-connecting t in-kernel)

    abstract
      ambient : Vanishes → (u v : H C.Cofiber .fst) →
        quotient .fst u ≡ quotient .fst v → ev .fst u ≡ ev .fst v
      ambient vanish = QuotientTest.descend (H C.Cofiber) (H B) ℤ/2 quotient ev (kernel vanish)
