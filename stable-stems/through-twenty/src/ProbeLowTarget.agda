{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowTarget where

-- Only the integral coordinate survives in the first relevant degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Data.Sum.Base using (inr)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import ProbeTargetCover using (module Degree; h; g; t)
open import TowerProbeEquations using (target)
open import BinarySubspace using (has; base; add; prop)
open import SteenrodCoefficient using (module Window)
import ProbeTargetWords
import BinaryLineKernel
import SingleEMBasis
import StableReduction

module L = BinaryLineKernel.At (H target 55) (At.red-two target 55) ∣ h ∣₂
private
  module D = Degree 55 (53 , refl) using (module Test)
  module E = D.Test (has L.line) (prop L.line) (add L.line) using (all)
  module J = ProbeTargetWords.L 54 0 h L.line using (all)
  module W = Window 54 0 using (on-point; point)
  abstract
    high : (i : target →∙ K 64) → (x : fst (H (K 64) 55)) → has L.line (coHomFun∙ 55 i x)
    high i x = subst (has L.line) (sym (cong (coHomFun∙ 55 i)
      (isContr→isProp (SingleEMBasis.below (K 64) 55 (isConnectedSubtr 57 8 (isConnectedEM 64))) x (0ₕ∙ 55))
      ∙ pres1 (snd (coHomHom∙ 55 i)))) (base L.line)
    low : has L.line (coHomFun∙ 55 h (W.point []))
    low = T.∣ inr (cong (coHomFun∙ 55 h)
      (sym (W.on-point [] refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
      ∙ cong ∣_∣₂ (∘∙-idʳ h)) ∣₁
abstract
  span : (x : fst (H target 55)) → has L.line x
  span = E.all (StableReduction.At.generates 53 55 (52 , refl) (52 , refl))
    (J.all (SingleEMBasis.Window.generate 54 0 (54 , refl)) (low , tt)) (high g) (high t)
