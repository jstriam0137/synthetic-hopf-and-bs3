{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeCofiberFiberClass where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
open import HopfInvariantOne.Geometry.SuspensionEvaluation using (inverse-loop; loop-coefficient-normalization)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D

module At {A B : Pointed₀} (f : A →∙ B) (n : ℕ) where
  private
    K = PointedArrow.Cofiber f
    F = fiber∙ f
    r = CG.Cogap.relative-loop f
    d = 2 + n
    i = ≃∙map (inverse-loop d)
    module E = Eval.Evaluation ℤ/2 n
    module C = Eval.Coefficients ℤ/2
    module G = AbGroupStr (ℤ/2 .snd)
  obs : (K →∙ EM∙ ℤ/2 (suc d)) → F →∙ EM∙ ℤ/2 d
  obs u = i ∘∙ (Ω→ u ∘∙ r)
  pull : coHomRed (suc d) ℤ/2 K → coHomRed d ℤ/2 F
  pull = ST.rec ST.isSetSetTrunc (λ u → ST.∣ obs u ∣₂)
  private
    point : (u : K →∙ EM∙ ℤ/2 (suc d)) (x : πAb n F .fst)
      → D.relative-evaluation n f ST.∣ u ∣₂ .fst x ≡ E.evaluate ST.∣ obs u ∣₂ .fst x
    point u x = cong (C.coefficient-hom (suc n) .fst)
      (sym (loop-shift-natural-point n u (πAbMap n r .fst x)))
      ∙ cong (λ h → h .fst (πAbMap n (Ω→ u) .fst (πAbMap n r .fst x))) (loop-coefficient-normalization n)
      ∙ cong (C.coefficient-hom n .fst) (cong (πAbMap n i .fst) (sym (map-compose n (Ω→ u) r x))
        ∙ sym (map-compose n i (Ω→ u ∘∙ r) x))
  -- This includes both cone edges and the path carried by the actual fiber point.
  evaluates : (u : coHomRed (suc d) ℤ/2 K) (x : πAb n F .fst)
    → D.relative-evaluation n f u .fst x ≡ E.evaluate (pull u) .fst x
  evaluates = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → G.is-set _ _)) point
