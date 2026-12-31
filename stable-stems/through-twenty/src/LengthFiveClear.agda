{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LengthFiveClear where

-- The next row after the exceptional degree-five column.
-- The only twist to control over S³ lies in π₈(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (inverse)
open import ColumnShift using (Connected)
open import LengthFive using (X; U; R; B; c; module F; module H)
open import FiveResidual using (Ω₄) renaming (F to W)
import OddJames
import LengthFiveTest
import HigherColumn
import GraphEdge
import ThreeTranslation
import CoprimeLoops

Period = Killed 24 (π'Gr 7 R)

module With (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
  Z = EM∙ A 23
  module Q = LengthFiveTest.Test A h
  module G = HigherColumn.At X c Z
  module D = GraphEdge.On 1 24 ThreeTranslation.homogeneous c Z
  module P = H.A.At.A.W Z
  M = const∙ B (Ω Z)

  y₂₂ : EM∙ A 22 ≡ Ω Z
  y₂₂ = EM≃ΩEM+1∙ 22
  y₂₁ : EM∙ A 21 ≡ Ω (Ω Z)
  y₂₁ = EM≃ΩEM+1∙ 21 ∙ cong Ω y₂₂
  y₂₀ : EM∙ A 20 ≡ Ω (Ω (Ω Z))
  y₂₀ = EM≃ΩEM+1∙ 20 ∙ cong Ω y₂₁
  y₁₉ : EM∙ A 19 ≡ Ω₄ Z
  y₁₉ = EM≃ΩEM+1∙ 19 ∙ cong Ω y₂₀

  abstract
    domain : Connected (U → R →∙ Z)
    domain = subst (λ Y → Connected (U → Y)) (sym (OddJames.On.sphere A 5 18))
      (Q.R₀.L.away 4 1 1 refl)

    loops : Connected (M ≡ M)
    loops = GraphEdge.along (isoToEquiv (invIso (ΩfunExtIso B (Ω Z))))
      (subst (λ Y → Connected (B →∙ Y)) y₂₁ (isOfHLevelRespectEquiv 0
        (fst (coHom≅coHomRed 20 A B)) (Q.R₀.L.away 5 0 2 refl)))

    connected : Connected G.C
    connected = HigherColumn.connected P.compare (λ _ → const∙ _ _) M
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → sym (rUnit _))) domain loops

    height : isOfHLevel 4 G.C
    height = G.size domain (subst (λ Y → Connected (U → R →∙ Y)) y₂₂ Q.small)
      (subst (λ Y → isEquiv (H.A.At.A.W.compare Y)) y₂₀ Q.regular)

    vanish : Period → Connected (W →∙ EM∙ A 19)
    vanish per = subst (λ Y → Connected (W →∙ Y)) (sym y₁₉)
      (D.vanish F.S.connected (ThreeTranslation.period per)
        (subst (λ Y → CoprimeLoops.Cancel 24 1 (W →∙ Y ∙)) y₁₉
          (CoprimeLoops.cohomology W A 5 23 19 1 h (inverse 5 24 4 19 refl)))
        21 (hLevelEM A 23) height connected)
