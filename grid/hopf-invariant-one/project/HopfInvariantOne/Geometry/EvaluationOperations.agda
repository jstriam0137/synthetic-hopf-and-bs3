{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EvaluationOperations where

-- Every operation which factors through a different EM degree has zero
-- evaluation on the matching homotopy group.  Actual positive Steenrod
-- squares satisfy this, whereas the normalized zeroth square is identity.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-identity)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.EMHomotopySupport as S

private
  module F₂ = AbGroupStr (ℤ/2 .snd)
  module K = E.Coefficients ℤ/2
  module Support = S.Support ℤ/2

module Evaluation (n : ℕ) {X : Pointed ℓ-zero} where
  module V = E.Evaluation ℤ/2 n

  different-degree-operation-zero : (d : ℕ) → ¬ (d ≡ 2 + n)
    → (operation : EM∙ ℤ/2 d →∙ EM∙ ℤ/2 (2 + n))
    → (u : coHomRed d ℤ/2 X) (x : πAb n X .fst)
    → V.evaluate (ST.map (operation ∘∙_) u) .fst x ≡ fzero
  different-degree-operation-zero d unequal operation = ST.elim
    (λ _ → isSetΠ λ _ → isOfHLevelPath 2 F₂.is-set _ _)
    (λ u x → cong (K.coefficient-hom n .fst) (πAbMap-compose-point n operation u x)
      ∙ cong (compGroupHom (πAbMap n operation) (K.coefficient-hom n) .fst)
        (isContr→isProp (Support.off-degree-contractible n d unequal)
          (πAbMap n u .fst x) (AbGroupStr.0g (πAb n (EM∙ ℤ/2 d) .snd)))
      ∙ IsGroupHom.pres1 (compGroupHom (πAbMap n operation) (K.coefficient-hom n) .snd))

  positive-square-zero : (d i : ℕ) → 0 < i → (degree : d + i ≡ 2 + n)
    → (u : coHomRed d ℤ/2 X) (x : πAb n X .fst)
    → V.evaluate (reduced-degree-map degree (SqRed⁺ d i u)) .fst x ≡ fzero
  positive-square-zero d i positive degree u x =
    cong (λ v → V.evaluate v .fst x) (associate u)
    ∙ different-degree-operation-zero d unequal operation u x
    where
    unequal : ¬ (d ≡ 2 + n)
    unequal equal = ¬-<-zero
      (subst (0 <_) (inj-m+ {m = d} (degree ∙ sym equal ∙ sym (+-zero d))) positive)

    operation = Support.degree-map degree ∘∙ Sq⁺∙ d i

    associate : (u : coHomRed d ℤ/2 X)
      → reduced-degree-map degree (SqRed⁺ d i u) ≡ ST.map (operation ∘∙_) u
    associate = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ u → cong ST.∣_∣₂ (sym (∘∙-assoc (Support.degree-map degree) (Sq⁺∙ d i) u)))

zeroth-square : {X : Pointed ℓ-zero} (d : ℕ) (u : coHomRed d ℤ/2 X)
  → reduced-degree-map (+-zero d) (SqRed⁺ d 0 u) ≡ u
zeroth-square d = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ u → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
    (funExt λ x → Sq⁺-identity d (u .fst x))))

zeroth-square-evaluation : {X : Pointed ℓ-zero} (n : ℕ)
  (u : coHomRed (2 + n) ℤ/2 X) (x : πAb n X .fst)
  → E.Evaluation.evaluate ℤ/2 n
      (reduced-degree-map (+-zero (2 + n)) (SqRed⁺ (2 + n) 0 u)) .fst x
    ≡ E.Evaluation.evaluate ℤ/2 n u .fst x
zeroth-square-evaluation n u x =
  cong (λ v → E.Evaluation.evaluate ℤ/2 n v .fst x) (zeroth-square (2 + n) u)
