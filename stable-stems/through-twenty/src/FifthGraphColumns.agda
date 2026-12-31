{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthGraphColumns where

-- Two successive columns above the first exceptional word.
-- At length six the coefficient is a unit modulo five.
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
open import ColumnShift using (Connected; move)
open import LengthFive using (X; U; R; B; c; S)
open import LengthFiveClear using (module With)
import OddJames
import LengthFiveTest
import HigherColumn
import GraphEdge
import GraphLoop
import GraphComponents

module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
  Z = EM∙ A 25
  Y = EM∙ A 24
  module Q = LengthFiveTest.Test A h
  module G = GraphLoop.At X c
  module C = GraphComponents.At S LengthFive.F.W.c A 24
  module D = G.A.A.At.A.W Z
  module P = G.A.A.At.A.W Y
  M = const∙ B (Ω Y)
  N = const∙ B (Ω Z)
  private
    y₂₃ : EM∙ A 23 ≡ Ω Y
    y₂₃ = EM≃ΩEM+1∙ 23
    y₂₂ : EM∙ A 22 ≡ Ω (Ω Y)
    y₂₂ = EM≃ΩEM+1∙ 22 ∙ cong Ω y₂₃
    z₂₄ : Y ≡ Ω Z
    z₂₄ = EM≃ΩEM+1∙ 24
    z₂₃ : EM∙ A 23 ≡ Ω (Ω Z)
    z₂₃ = y₂₃ ∙ cong Ω z₂₄

    abstract
      domain : Connected (U → R →∙ Y)
      domain = subst (λ W → Connected (U → W)) (sym (OddJames.On.sphere A 5 19))
        (Q.R₀.L.away 4 2 0 refl)

      loops : Connected (M ≡ M)
      loops = GraphEdge.along (isoToEquiv (invIso (ΩfunExtIso B (Ω Y))))
        (subst (λ W → Connected (B →∙ W)) y₂₂ (isOfHLevelRespectEquiv 0
          (fst (coHom≅coHomRed 21 A B)) (Q.R₀.L.away 5 1 1 refl)))

      connected : Connected (G.C Y)
      connected = HigherColumn.connected P.compare (λ _ → const∙ _ _) M
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → sym (rUnit _))) domain loops

      height : isOfHLevel 5 (G.C Y)
      height = G.height Y connected (subst (λ W → isOfHLevel 4 (G.C W)) y₂₃ (With.height A h))

      sixth : isEquiv (ST.map D.compare)
      sixth = subst (λ u → isEquiv (ST.map (GraphComponents.At.D.D.W.compare S u A 24)))
        (isPropIsContr LengthFive.F.W.c G.A.A.c₃) (C.column (Q.M.column 4 (inverse 5 6 1 1 refl)))

      next-loops : Connected (N ≡ N)
      next-loops = GraphEdge.along (isoToEquiv (invIso (ΩfunExtIso B (Ω Z))))
        (subst (λ W → Connected (B →∙ W)) z₂₃ (isOfHLevelRespectEquiv 0
          (fst (coHom≅coHomRed 22 A B)) (Q.R₀.L.away 5 2 0 refl)))

  abstract
    connected₂₄ : Connected (G.C Y)
    connected₂₄ = connected

    height₂₄ : isOfHLevel 6 (G.C Y)
    height₂₄ = isOfHLevelSuc 5 height

    connected₂₅ : Connected (G.C Z)
    connected₂₅ = GraphComponents.connected D.compare (λ _ → const∙ _ _) N
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → sym (rUnit _)))
      sixth next-loops

    height₂₅ : isOfHLevel 6 (G.C Z)
    height₂₅ = isOfHLevelΩ→isOfHLevel 4 (move connected₂₅ (G.base Z)
      (λ p → isOfHLevel 5 (p ≡ p)) (λ _ → isPropIsOfHLevel 5)
      (isOfHLevelRespectEquiv 5 (invEquiv (G.loops Z))
        (subst (λ W → isOfHLevel 5 (G.C W)) z₂₄ height)))
