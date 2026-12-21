{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthInvolutionCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class; suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
open IsGroupHom

open import FifthInvolution using (degree₂; u)
open import FifthInvolutionBracket using (module At)
open import NineDetector using (Choice)

-- A formulation independent of the chosen octonionic representative.
-- Any non-null map S¹² → S⁵ with a specified post-degree-two filling works.
open import Cubical.Data.Sum as Sum using ()
open import UnstableClient using (twelve-five)
open import FifthInvolution using (nonzero; order; E)
import UnstableFiveMono
import SevenSplit

module Criterion (g : S₊∙ 12 →∙ S₊∙ 5) (nz : ¬ (∣ g ∣₂ ≡ 1π' 12)) where
  private module H = SevenSplit.Half 29 15 refl FifthInvolution.A twelve-five

  opaque
    unique : ∣ degree₂ ∘∙ g ∣₂ ≡ 1π' 12 → ∣ g ∣₂ ≡ u
    unique p = Sum.rec (λ t → Empty.rec (nz t)) (λ t → t)
      (H.unique u order nonzero ∣ g ∣₂ (UnstableFiveMono.injective _
        (homPresℤ· E ∣ g ∣₂ (pos 2) ∙ sym (target-degree g 2)
          ∙ cong (S.map (_∘∙ suspMap 11 g)) (sym (suspended-degree-class 4 2))
          ∙ cong ∣_∣₂ (sym (suspend-composite-at 4 11 degree₂ g))
          ∙ cong (fst E) p ∙ pres1 (snd E))))

  choose : degree₂ ∘∙ g ≡ const∙ _ _ → Choice
  choose p = At.complement (g , unique (cong ∣_∣₂ p)) p

open import Cubical.Foundations.Equiv using (compEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Relation.Nullary using (isProp¬)
import FifthInvolutionChoice as C

Input = Σ[ g ∈ (S₊∙ 12 →∙ S₊∙ 5) ]
  (¬ (∣ g ∣₂ ≡ 1π' 12)) × (degree₂ ∘∙ g ≡ const∙ _ _)

private
  forward : S.∥ Input ∥₂ → C.Classes
  forward = S.map λ { (g , n , p) → (g , Criterion.unique g n (cong ∣_∣₂ p)) , p }

  back : C.Classes → S.∥ Input ∥₂
  back = S.map λ { ((g , h) , p) → g , (λ e → nonzero (sym h ∙ e)) , p }

  opaque
    section : (x : C.Classes) → forward (back x) ≡ x
    section = S.elim (λ _ → S.isSetPathImplicit) λ { ((g , h) , p) →
      cong (λ (z : ∣ g ∣₂ ≡ u) → ∣ (g , z) , p ∣₂)
        (S.squash₂ ∣ g ∣₂ u (Criterion.unique g (λ e → nonzero (sym h ∙ e)) (cong ∣_∣₂ p)) h) }

    retract : (x : S.∥ Input ∥₂) → back (forward x) ≡ x
    retract = S.elim (λ _ → S.isSetPathImplicit) λ { (g , n , p) →
      cong (λ (z : ¬ (∣ g ∣₂ ≡ 1π' 12)) → ∣ g , z , p ∣₂)
        (isProp¬ (∣ g ∣₂ ≡ 1π' 12) (λ e → nonzero (sym (Criterion.unique g n (cong ∣_∣₂ p)) ∙ e)) n) }

equivalence : S.∥ Input ∥₂ ≃ Choice
equivalence = compEquiv (isoToEquiv (iso forward back section retract)) C.equivalence
