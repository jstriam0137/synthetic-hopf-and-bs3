{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NextGraphColumn where

-- At degree 26 the target loop components need not vanish.
-- The length-six column maps onto them and gives connectivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (inverse)
open import ColumnShift using (Connected; move; One; Component; by-equiv; after-one; chain)
open import LengthFive using (X; U; R; B; c; S)
open import LengthFiveClear using (module With)
import OddJames
import LengthFiveTest
import HigherColumn
import GraphEdge
import GraphLoop
import GraphComponents

open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
import ConnectedEvaluation as Eval
import FifthGraphColumns

module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
  module Q = FifthGraphColumns.At A h
  module G = Q.G
  module P = G.A.PullGraph
  Z = EM∙ A 26
  module D = G.A.At Z

  private
    y : Q.Z ≡ Ω Z
    y = EM≃ΩEM+1∙ 25
    module R₀ = G.A.At Q.Z
    W = R₀.W.compare

    abstract
      domain : Connected (U → R →∙ Z)
      domain = subst (λ V → Connected (U → V)) (sym (OddJames.On.sphere A 5 21))
        (Q.Q.R₀.L.away 5 0 2 refl)

      sixth : Component W
      sixth = subst (λ u → Component (GraphComponents.At.D.D.W.compare S u A 24))
        (isPropIsContr LengthFive.F.W.c G.A.A.c₃) (Q.C.column (Q.Q.M.column 4 (inverse 5 6 1 1 refl)))

      onto : Component (P.F Q.Z)
      onto = rCancelIsEquiv (ST.map (P.F Q.Z)) (ST.map R₀.P.pack)
        (subst isEquiv (funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong ST.∣_∣₂ (sym (R₀.G.square g)))) (snd (compEquiv (ST.map W , sixth)
          (ST.map (fst R₀.G.out) , by-equiv _ (snd R₀.G.out)))))
        (by-equiv R₀.P.pack R₀.P.packing)

      loops : One D.W.compare D.X₀
      loops = after-one D.W.compare D.G.out _ D.G.square D.X₀
        (chain (cong D.G.pre) (cong D.P.pack)
          (subst (One D.G.pre) (sym D.zero)
            (P.one Z (subst (λ V → Component (P.F V)) y onto)))
          (by-equiv _ (isEquiv→isEmbedding D.P.packing _ _)))

  abstract
    connected : Connected (G.C Z)
    connected = subst (λ z → Connected (fiber D.W.compare z))
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → sym (rUnit _)))
      (Eval.At.fibre D.W.compare D.X₀ domain loops)

    height : isOfHLevel 7 (G.C Z)
    height = isOfHLevelΩ→isOfHLevel 5 (move connected (G.base Z)
      (λ p → isOfHLevel 6 (p ≡ p)) (λ _ → isPropIsOfHLevel 6)
      (isOfHLevelRespectEquiv 6 (invEquiv (G.loops Z))
        (subst (λ V → isOfHLevel 6 (G.C V)) y Q.height₂₅)))
