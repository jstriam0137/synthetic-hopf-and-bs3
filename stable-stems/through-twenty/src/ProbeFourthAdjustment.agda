{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeFourthAdjustment where

-- The fourth component need not be killed on the probe. Its only
-- relevant reading can be toggled by translating in the sixth slot.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import StableProfiles using (P3; P2; R3)
open import AdamsStage using (Spots; module State)
import PartialFifthStage
import TwentyRelativeTranslation
import TwentyRelativeDomain
import TwentyRelativeStage

module Over (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : TwentyRelativeStage.At.Realization false X o ready presented) where
  module C = TwentyRelativeDomain.On false X o
  private
    module T₄ = TwentyRelativeTranslation.Over false X o ready presented v
      using (Result; turn; realizes; module Result)
  Y = C.next
  m = C.m ∘∙ (C.p ∘∙ C.projection)
  b = fst (v (4 , tt))
  module Partial = PartialFifthStage.Along Y (λ i → fst (v i))
    using (module At-map; projection; next)

  module For {U : Pointed₀} (χ : AbGroupHom (H U 63) Scalars) where
    module A (g : U →∙ Y) = Partial.At-map U g
    reads : (g : U →∙ Y) → Bool
    reads g = fst χ (coHomFun∙ 63 g (SqRed⁺ 61 2 ∣ b ∣₂))

    adjust : Bool → (U →∙ Y) → (U →∙ Y)
    adjust false g = g
    adjust true g = T₄.turn ∘∙ g

    normalized : (U →∙ Y) → (U →∙ Y)
    normalized g = adjust (reads g) g

    module Start (g : U →∙ Y) (inputs : A.Inputs g)
      (live : fst χ (coHomFun∙ 63 g (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ m ∣₂))) ≡ true) where
      Evidence : (U →∙ Y) → Type
      Evidence h = (C.projection ∘∙ h ≡ C.projection ∘∙ g) × A.Inputs h × (reads h ≡ false)
      Goal = Σ[ h ∈ (U →∙ Y) ] Evidence h
      private
        module V = AbGroupStr (snd (H Y 61))
        module W = AbGroupStr (snd (H Y 63))
        abstract
          stays : (d : ℕ) (u : Y →∙ K d) (θ : Y →∙ Y) → ∣ u ∘∙ θ ∣₂ ≡ ∣ u ∣₂ →
            ∣ u ∘∙ g ∣₂ ≡ 0ₕ∙ d → ∣ u ∘∙ (θ ∘∙ g) ∣₂ ≡ 0ₕ∙ d
          stays d u θ p a = cong ∣_∣₂ (sym (∘∙-assoc u θ g)) ∙ cong (coHomFun∙ d g) p ∙ a

        module Shift (θ : Y →∙ Y) (z : T₄.Result θ) where
          private
            module R = T₄.Result z using (row0; row1; row2; row3; row4; row5)
            x = ∣ b ∣₂
            y = SqRed⁺ 60 1 ∣ m ∣₂
            u = SqRed⁺ 61 2 x
            w = SqRed⁺ 61 2 y
            r = coHomHom∙ {G = ℤ/2} 63 g
            abstract
              value : reads g ≡ true → reads (θ ∘∙ g) ≡ false
              value p = cong (fst χ) (sym (Functor.compose ℤ/2 63 g θ u)
                ∙ cong (fst r) (SqRed⁺-natural 61 2 θ x ∙ cong (SqRed⁺ 61 2) R.row4
                  ∙ pres· (snd (SqRed⁺Hom {A = Y} 61 2)) x y) ∙ pres· (snd r) u w)
                ∙ pres· (snd χ) (fst r u) (fst r w)
                ∙ cong₂ (AbGroupStr._+_ (snd Scalars)) p live
              small : A.Inputs (θ ∘∙ g)
              small = stays 46 (fst (v (0 , tt))) θ R.row0 (fst (inputs)) ,
                stays 53 (fst (v (1 , tt))) θ R.row1 (fst (snd (inputs))) ,
                stays 55 (fst (v (2 , tt))) θ R.row2 (fst (snd (snd (inputs)))) ,
                stays 60 (fst (v (3 , tt))) θ R.row3 (fst (snd (snd (snd (inputs))))) ,
                stays 63 (fst (v (5 , tt))) θ R.row5 (snd (snd (snd (snd (inputs)))))
          abstract
            result : reads g ≡ true → A.Inputs (θ ∘∙ g) × (reads (θ ∘∙ g) ≡ false)
            result p = small , value p

        module Turn = T₄.Result T₄.realizes using (projection)
        select : (a : Bool) → reads g ≡ a → Evidence (adjust a g)
        select false p = refl , inputs , p
        select true p = sym (∘∙-assoc C.projection T₄.turn g) ∙ cong (_∘∙ g) Turn.projection ,
          Shift.result T₄.turn T₄.realizes p

      abstract
        valid : Evidence (normalized g)
        valid = select (reads g) refl

      module Marked (P : (U →∙ Y) → Type) (mark : P g)
        (keeps : (θ : Y →∙ Y) → C.projection ∘∙ θ ≡ C.projection → T.∥ P (θ ∘∙ g) ∥₁) where
        Result = Σ[ a ∈ Goal ] P (fst a)
        private
          choose′ : (a : Bool) → reads g ≡ a → T.∥ Result ∥₁
          choose′ false p = T.∣ (g , refl , inputs , p) , mark ∣₁
          choose′ true p = T.map (λ q → (adjust true g , select true p) , q)
            (keeps T₄.turn Turn.projection)
        abstract
          obtain : T.∥ Result ∥₁
          obtain = choose′ (reads g) refl

      abstract
        obtain : T.∥ Goal ∥₁
        obtain = T.∣ normalized g , valid ∣₁
