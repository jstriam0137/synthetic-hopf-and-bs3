{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ExtraCycles where

-- R₈ and R₁₀ admit cohomology lifts. We keep these classes on the
-- first observation fibre, leaving all later observation maps unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import StemSeven.HighObservationExpressions as W
import StemSeven.HighFirstStage as First
import StemSeven.ExtraRelations as R
import StemSeven.ExtraClosure as Closure

module At (r : First.Stage.R.RealizationData) where
  module F = First.Stage.R.Chosen r
  module I = First.I
  module D = First.Stage.Chosen r using (differential-on-expression)
  module E = Closure.At I.C.Cofiber First.u using (closes8; closes10)
  module L (d : ℕ) = LES.Sequence F.S.projection ℤ/2 d using (connecting; kernel-quotient-image-connecting)

  value : {d : ℕ} → W.E.Term d → coHomRed d ℤ/2 F.C.Cofiber
  value = W.E.evaluate (Real.CohomologySquares F.C.Cofiber) F.layer-generator

  private
    target = Gr.shift (Real.CohomologySquares I.C.Cofiber)
    abstract
      realize : (d : ℕ) → ¬ (suc d ≡ 20) → (t : W.E.Term (suc d))
        → W.E.evaluate target First.boundary t ≡ 0ₕ∙ (suc (suc d))
        → isInIm (L.connecting d) (value t)
      realize d ne t close = L.kernel-quotient-image-connecting d (value t)
        (LES.Sequence.connecting-injective-if-restriction-zero I.S.projection ℤ/2 (suc d)
          zero _ (D.differential-on-expression t ∙ close))
        where
        zero : (x : coHomRed (suc d) ℤ/2 (S₊∙ 20))
             → coHomFun∙ (suc d) I.S.projection x ≡ 0ₕ∙ (suc d)
        zero x = cong (coHomFun∙ (suc d) I.S.projection) (I.other-degree d ne x)
          ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} (suc d) I.S.projection .snd)

  abstract
    lift8 : isInIm (L.connecting 26) (value R.r8)
    lift8 = realize 26 (λ p → <→≢ (6 , refl) (sym p)) R.r8 E.closes8

    lift10 : isInIm (L.connecting 28) (value R.r10)
    lift10 = realize 28 (λ p → <→≢ (8 , refl) (sym p)) R.r10 E.closes10
