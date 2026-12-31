{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedPartialLift where

-- The secondary test needs a lift through all but the fourth
-- coordinate. Fix the bit in that coordinate before forming the lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsStage using (Spots; module State)
open import StableProfiles using (P2; P3; R3)
import RelativeThirdCoordinate
import TwentyRelativeDomain
import ProbeFourthAdjustment
import TwentyRelativeStage as Stage

module Over (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : Stage.At.Realization false X o ready presented) where
  module A = RelativeThirdCoordinate.Over false X o using (module C; m; t; reads)
  module B = ProbeFourthAdjustment.Over X o ready presented v
    using (module Partial; module For)
  module C = A.C

  Y = C.next
  module On (U : Pointed₀) (χ : AbGroupHom (H U 63) Scalars)
      (x : fst (H U 60)) (a : fst (H U 63)) (marked : fst χ a ≡ true) where
    module J = B.For χ using (reads; normalized; module Start)
    Good : (U →∙ Y) → Type
    Good f = (coHomFun∙ 60 f ∣ A.m ∣₂ ≡ x) × (coHomFun∙ 63 f ∣ A.t ∣₂ ≡ a) × (J.reads f ≡ false)
    Result = Σ[ j ∈ (U →∙ B.Partial.next) ] Good (B.Partial.projection ∘∙ j)
    module Along (g : U →∙ Y) (inputs : B.Partial.At-map.Inputs U g)
      (base : coHomFun∙ 60 g ∣ A.m ∣₂ ≡ x) (top : coHomFun∙ 63 g ∣ A.t ∣₂ ≡ a) where
      private
        abstract
          live : fst χ (coHomFun∙ 63 g (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ A.m ∣₂))) ≡ true
          live = cong (fst χ) (cong (coHomFun∙ 63 g) (sym A.reads) ∙ top) ∙ marked
        module R = J.Start g inputs live using (valid)
        abstract
          stays : (n : ℕ) (u : C.B →∙ K n) (h : U →∙ Y) →
            C.projection ∘∙ h ≡ C.projection ∘∙ g → ∣ (u ∘∙ C.projection) ∘∙ h ∣₂ ≡ ∣ (u ∘∙ C.projection) ∘∙ g ∣₂
          stays n u h e = cong ∣_∣₂ (∘∙-assoc u C.projection h ∙ cong (u ∘∙_) e ∙ sym (∘∙-assoc u C.projection g))
          good : (h : U →∙ Y) → C.projection ∘∙ h ≡ C.projection ∘∙ g → J.reads h ≡ false → Good h
          good h p b =
            ((cong ∣_∣₂ (cong (_∘∙ h) (sym (∘∙-assoc C.m C.p C.projection))) ∙ stays 60 (C.m ∘∙ C.p) h p
              ∙ cong ∣_∣₂ (cong (_∘∙ g) (∘∙-assoc C.m C.p C.projection)) ∙ base) ,
             (cong ∣_∣₂ (cong (_∘∙ h) (sym (∘∙-assoc TwentyRelativeDomain.I.s C.q C.projection)))
              ∙ stays 63 (TwentyRelativeDomain.I.s ∘∙ C.q) h p
              ∙ cong ∣_∣₂ (cong (_∘∙ g) (∘∙-assoc TwentyRelativeDomain.I.s C.q C.projection)) ∙ top) , b)

      reference : U →∙ Y
      reference = J.normalized g

      abstract
        marked-reference : Good reference
        marked-reference = good reference (fst R.valid) (snd (snd R.valid))

        over : T.∥ Σ[ b ∈ Result ] B.Partial.projection ∘∙ fst b ≡ reference ∥₁
        over = T.map (λ { (j , e) → (j , subst Good (sym e) marked-reference) , e })
          (B.Partial.At-map.obtain U reference (fst (snd R.valid)))

        obtain : T.∥ Result ∥₁
        obtain = T.map fst over
