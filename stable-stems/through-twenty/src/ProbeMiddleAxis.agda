{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeMiddleAxis where

-- The degree-51 parameter has an integral lift. Only the projective
-- summand uses evenness. The other summand is already a Bockstein.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; _+ₕ∙_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙; SqRed⁺-natural)
open import AdamsTerms using (module At)
open import TowerProbe using (P; G; p; r; x; a)
open import ProjectiveOverlap using (clear)
open import SuspendedProjectiveClass using (K)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
import IntegralModTwoSum
import IntegralReductionFibre
import SphereReductionDomain

module I = SphereReductionDomain.At 50
Integral = Σ[ c ∈ (G →∙ I.Z) ] ∣ I.s ∘∙ c ∣₂ ≡ ∣ x ∣₂
ι = ∣ idfun∙ (K 50) ∣₂
Bockstein = Σ[ β ∈ (K 50 →∙ I.Z) ] ∣ I.s ∘∙ β ∣₂ ≡ SqRed⁺ 50 1 ι

private
  module A = At G using (module M; module R; V; two)
  module Addition = IntegralModTwoSum.At 50 using (reads; sum)
  t = Sq⁺∙ 48 2 ∘∙ r

  abstract
    lift-a : T.∥ Σ[ b ∈ (P →∙ I.Z) ] I.s ∘∙ b ≡ a ∥₁
    lift-a = IntegralReductionFibre.At.lift 49 (clear 43 4 _ (isConnectedKn 51)
      (Tr.isOfHLevelTrunc _)) a

    input : ∣ x ∣₂ ≡ ∣ a ∘∙ p ∣₂ +ₕ∙ SqRed⁺ 48 3 ∣ r ∣₂
    input = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

    pull : (l : Bockstein) → ∣ I.s ∘∙ (fst l ∘∙ t) ∣₂ ≡ SqRed⁺ 48 3 ∣ r ∣₂
    pull (β , e) = cong ∣_∣₂ (sym (∘∙-assoc I.s β t)) ∙ cong (coHomFun∙ 51 t) e
      ∙ SqRed⁺-natural 50 1 t ι ∙ cong (SqRed⁺ 50 1) (cong ∣_∣₂ (∘∙-idʳ t))
      ∙ A.R.faithful 51 _ _ (A.R.word-agrees 48 (1 ∷ 2 ∷ []) ∣ r ∣₂
        ∙ sym (M.+IdR _) ∙ sym (R.sound 5 ((1 ∷ 2 ∷ []) ∷ []))
        ∙ R.sound 5 ((3 ∷ []) ∷ []) ∙ M.+IdR _
        ∙ sym (A.R.word-agrees 48 (3 ∷ []) ∣ r ∣₂))
      where
      module R = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 48) ∣ r ∣₂)
      module M = AbGroupStr (snd A.V)

abstract
  exists : Bockstein → T.∥ Integral ∥₁
  exists l = T.map (λ { (z , e) → Addition.sum (z ∘∙ p) (fst l ∘∙ t) ,
    Addition.reads (z ∘∙ p) (fst l ∘∙ t)
    ∙ cong₂ _+ₕ∙_ (cong ∣_∣₂ (sym (∘∙-assoc I.s z p) ∙ cong (_∘∙ p) e)) (pull l) ∙ sym input }) lift-a
