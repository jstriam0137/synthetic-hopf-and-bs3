{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.KernelGoal where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; 0ₕ∙)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import StemSeven.ExtraCycles as Cycles
import StemSeven.ExtraRelations as R
import StemSeven.HighFirstStage as First

module At (r : First.Stage.R.RealizationData) where
  module C = Cycles.At r using (value; module F)
  module D = LC.Differential C.F.S.projection First.I.S.projection ℤ/2 29 using (differential)
  H = coHomRedGr 29 ℤ/2 C.F.C.Cofiber
  module A = AbGroupStr (H .snd)
  Goal : Type₁
  Goal = (P : H .fst → Type₀) → ((x : H .fst) → isProp (P x))
    → P A.0g → ({x y : H .fst} → P x → P y → P (x A.+ y))
    → P (C.value R.k62) → P (C.value R.k8)
    → P (C.value R.k42) → P (C.value R.k6) → P (C.value R.k5)
    → P (C.value R.k2) → P (C.value R.k0)
    → (x : H .fst) → D.differential .fst x ≡ 0ₕ∙ 30 → P x
