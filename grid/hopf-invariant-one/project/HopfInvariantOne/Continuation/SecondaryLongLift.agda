{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SecondaryLongLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.CanonicalLoopLES as Loop
import HopfInvariantOne.ExactCouple.FiniteWindow as W

-- A zero d₂ allows the boundary of this very representative to lift two
-- tower arrows. Correct the intermediate lift by an incoming boundary.
module At (tower : TowerSix ℓ-zero) (n : ℕ) where
  private
    open TowerSix tower
    module U = Shift.Window tower n
    module D = U.Differential
    module V = W.SecondaryWindow U.window
    module B = D.Bg
    module C = D.Cg
    module M = D.TH.Mg

  module On (x : D.SH.Cycles .fst) where
    LongLift = PT.∥ Σ[ v ∈ πAb (2 + n) X₄ .fst ]
      (πAbMap (2 + n) (i₂ ∘∙ i₃) .fst v ≡ V.boundary .fst (x .fst)) ∥₁

    Vanishes = U.geometric-d₂ .fst (D.SH.class x) ≡ D.TH.Hg.0g

    vanishes : LongLift → Vanishes
    vanishes = PT.rec (D.TH.Hg.is-set _ _) λ { (v , along) →
      D.d2-compute x (πAbMap (2 + n) i₃ .fst v)
        (sym (map-compose (2 + n) i₂ i₃ v) ∙ along)
      ∙ cong D.TH.class (D.TH.cycle≡ (LES.Sequence.boundary-forward-zero i₃ (suc n) v)) }

    private
      improve : (u : D.CycleLift x) → D.TH.class (D.layer-cycle (u .fst)) ≡ D.TH.Hg.0g
        → LongLift
      improve (c , step-c) killed = PT.rec PT.squash₁ correct
        (D.TH.class-zero→image (D.layer-cycle c) killed)
        where
        correct : Σ[ a ∈ D.T.Incoming .fst ]
          (D.TH.boundaryHom .fst a ≡ D.layer-cycle c) → LongLift
        correct (a , equal) = PT.map
          (λ { (v , p) → v , map-compose (2 + n) i₂ i₃ v
            ∙ cong (V.step .fst) p ∙ same-step ∙ step-c })
          (LES.Sequence.kernel-boundary i₃ (suc n) improved layer-zero)
          where
          correction = V.priorBoundary .fst a
          improved = c C.- correction
          layer-zero : V.layer .fst improved ≡ M.0g
          layer-zero = IsGroupHom.pres· (V.layer .snd) c (C.- correction)
            ∙ cong (M._+_ (V.layer .fst c))
                (IsGroupHom.presinv (V.layer .snd) correction
                  ∙ cong (M.-_) (V.target-incoming a ∙ cong fst equal))
            ∙ M.+InvR (V.layer .fst c)
          same-step : V.step .fst improved ≡ V.step .fst c
          same-step = IsGroupHom.pres· (V.step .snd) c (C.- correction)
            ∙ cong (B._+_ (V.step .fst c))
                (IsGroupHom.presinv (V.step .snd) correction
                  ∙ cong (B.-_) (Loop.Sequence.forward-projection-zero i₂ (2 + n) a)
                  ∙ GroupTheory.inv1g (AbGroup→Group V.B))
            ∙ B.+IdR _

    lifts : Vanishes → LongLift
    lifts zero-d₂ = PT.rec PT.squash₁
      (λ { (c , p) → improve (c , p) (sym (D.d2-compute x c p) ∙ zero-d₂) })
      (D.lift-exists x)
