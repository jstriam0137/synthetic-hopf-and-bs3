{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbePartialReference where

-- Every normalized probe admits a reading for each fifth operation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)

private module ProbeNormFifth where
  -- All the coordinates needed to evaluate a relative fifth operation.

  private module ProbePlusNormalization where
    -- Normalize the fifth row by a specified integral correction.
    -- No null or integral lift is chosen by truncation elimination.

    private module ProbePlusCorrection where
      -- A closed class on U⁺ has a unique ancestor on U. Its first
      -- square is either zero or the new relation. That bit is unique,
      -- so either the old section or the old section plus the tautological
      -- lift gives an actual integral representative of the original class.
      open IsGroupHom

      open import Cubical.Data.Sum using (isProp⊎)
      open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
      open import Cubical.Data.Sigma using (Σ≡Prop)
      open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
      open import TowerProbe using (G)
      open import TowerProbeEquations using (module C; module I)
      open import ProbePlus using (module Top; module Out)
      import ProbePlusCohomology
      import ProbeIntegralCorrection
      import IntegralModTwoSum

      module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
        open ProbePlusCohomology.On c e using (U; U⁺; d; βQ; Q; Q⁺lift; Q⁺reads; readsβ;
          onto; injective; kernel; live)
        module Old = ProbeIntegralCorrection.Over c e using (represent)
        module Sum = IntegralModTwoSum.At 62
        private
          module A = AbGroupStr (snd (H U 63))
          module B = AbGroupStr (snd (H U⁺ 63))
          module V = AbGroupStr (snd (H U 64))

          Parent : fst (H U⁺ 63) → Type
          Parent x = Σ[ y ∈ fst (H U 63) ] coHomFun∙ 63 d y ≡ x
          Branch : fst (H U 63) → Type
          Branch y = (SqRed⁺ 63 1 y ≡ V.0g) ⊎ (SqRed⁺ 63 1 y ≡ ∣ Out.s ∘∙ βQ ∣₂)

          abstract
            unique : (x : fst (H U⁺ 63)) → isProp (Parent x)
            unique x (y , p) (z , q) = Σ≡Prop (λ _ → B.is-set _ _)
              (isInjective→isMono (coHomHom∙ 63 d) injective {x = y} {y = z} (p ∙ sym q))

            bit : (y : fst (H U 63)) → isProp (Branch y)
            bit y = isProp⊎ (V.is-set _ _) (V.is-set _ _) (λ p q → live (sym q ∙ p))

            corrected : (y : fst (H U 63)) → SqRed⁺ 63 1 y ≡ ∣ Out.s ∘∙ βQ ∣₂ →
              SqRed⁺ 63 1 (y A.+ ∣ Q ∣₂) ≡ V.0g
            corrected y p = pres· (snd (SqRed⁺Hom {A = U} 63 1)) y ∣ Q ∣₂
              ∙ cong₂ V._+_ (p ∙ readsβ) refl ∙ At.red-two U 64 _

            pull : (g : U →∙ Top.Z) → ∣ Top.s ∘∙ (g ∘∙ d) ∣₂ ≡ coHomFun∙ 63 d ∣ Top.s ∘∙ g ∣₂
            pull g = cong ∣_∣₂ (sym (∘∙-assoc Top.s g d))

            choose : (y : fst (H U 63)) → Branch y →
              Σ[ g ∈ (U⁺ →∙ Top.Z) ] ∣ Top.s ∘∙ g ∣₂ ≡ coHomFun∙ 63 d y
            choose y (inl p) = fst a ∘∙ d , pull (fst a) ∙ cong (coHomFun∙ 63 d) (snd a)
              where
              a : Σ[ g ∈ (U →∙ Top.Z) ] ∣ Top.s ∘∙ g ∣₂ ≡ y
              a = Old.represent y p
            choose y (inr p) = Sum.sum (fst a ∘∙ d) Q⁺lift ,
              Sum.reads (fst a ∘∙ d) Q⁺lift ∙ cong₂ B._+_ (pull (fst a) ∙ cong (coHomFun∙ 63 d) (snd a)) Q⁺reads
              ∙ sym (pres· (snd (coHomHom∙ 63 d)) (y A.+ ∣ Q ∣₂) ∣ Q ∣₂)
              ∙ cong (coHomFun∙ 63 d) (sym (A.+Assoc _ _ _) ∙ cong (y A.+_) (At.red-two U 63 _) ∙ A.+IdR _)
              where
              a : Σ[ g ∈ (U →∙ Top.Z) ] ∣ Top.s ∘∙ g ∣₂ ≡ y A.+ ∣ Q ∣₂
              a = Old.represent (y A.+ ∣ Q ∣₂) (corrected y p)

        abstract
          represent : (x : fst (H U⁺ 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 →
            Σ[ g ∈ (U⁺ →∙ Top.Z) ] ∣ Top.s ∘∙ g ∣₂ ≡ x
          represent x q = step (T.rec (unique x) (λ z → z) (onto x))
            where
            step : Parent x → Σ[ g ∈ (U⁺ →∙ Top.Z) ] ∣ Top.s ∘∙ g ∣₂ ≡ x
            step (y , p) = fst a , snd a ∙ p
              where
              v : Branch y
              v = T.rec (bit y) (λ z → z) (kernel (SqRed⁺ 63 1 y)
                (SqRed⁺-natural 63 1 d y ∙ cong (SqRed⁺ 63 1) p ∙ q))
              a : Σ[ g ∈ (U⁺ →∙ Top.Z) ] ∣ Top.s ∘∙ g ∣₂ ≡ coHomFun∙ 63 d y
              a = choose y v

    import Cubical.HITs.SetTruncation as ST
    open IsGroupHom

    open import TowerProbe using (G)
    open import TowerProbeEquations using (module C; module I)
    open import TwentyRelativeDomain using () renaming (module I to Top)
    open import StableProfiles using (P3; P2; R3)
    open import AdamsStage using (Spots; module State)
    import ProbeFifthRule
    import ProbePlus

    import ProbeIntegralShift
    import TwentyRelativeStage as Stage

    module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
      open ProbePlus.On c e public using (U⁺)
      module Section = ProbePlusCorrection.On c e using (represent)
      module V = AbGroupStr (snd (H U⁺ 63))

      correction : (x : fst (H U⁺ 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 → U⁺ →∙ Top.Z
      correction x p = fst (Section.represent x p)

      abstract
        reads : (x : fst (H U⁺ 63)) (p : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64) →
          x V.+ ∣ Top.s ∘∙ correction x p ∣₂ ≡ 0ₕ∙ 63
        reads x p = cong (x V.+_) (snd (Section.represent x p)) ∙ At.red-two U⁺ 63 x

        coherent : (x y : fst (H U⁺ 63)) (p : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64) (q : SqRed⁺ 63 1 y ≡ 0ₕ∙ 64) →
          x ≡ y → correction x p ≡ correction y q
        coherent x y p q h i = correction (h i) (isProp→PathP
          (λ j → ST.squash₂ (SqRed⁺ 63 1 (h j)) (0ₕ∙ 64)) p q i)

      module Over (X : Pointed₀) (o : Spots P3 42 X)
          (ready : State.Ready P3 42 X o 32)
          (presented : State.From.Presented P3 42 X o P2 R3 32) where
        module A = ProbeIntegralShift.Over X o ready presented
          using (Y; base; translate; fixed; preserves; module For; module S)
        open A using (Y)
        module For (v : A.S.Realization) (g : U⁺ →∙ Y)
            (e₀ : ∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46)
            (e₂ : ∣ fst (v (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
            (e₃ : ∣ fst (v (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60) where
          module R = A.For v using (last; u)
          module Rule = ProbeFifthRule.On.At-map U⁺ Y (λ i → fst (v i)) using (law)
          x = coHomFun∙ 63 g R.u
          abstract
            value : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64
            value = Rule.law (Stage.At.Given.relation false X o ready presented v) g e₀ e₂
              ∙ cong (SqRed⁺ 60 4) e₃ ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 60 4))
          change = correction x value
          normalized = A.translate g change

          abstract
            fixed : fst (A.base ∘∙ normalized) ≡ fst (A.base ∘∙ g)
            fixed = A.fixed g change

            preserves : (d : ℕ) → d < 63 → (u : fst (H Y d)) →
              coHomFun∙ d normalized u ≡ coHomFun∙ d g u
            preserves = A.preserves g change

            fifth : ∣ fst (v (5 , tt)) ∘∙ normalized ∣₂ ≡ 0ₕ∙ 63
            fifth = R.last g change ∙ reads x value

  open IsGroupHom

  open import TowerProbe using (G)
  open import TowerProbeEquations using (module C; module I)
  open import TwentyRelativeDomain using () renaming (module I to Top)
  open import StableProfiles using (P3; P2; R3)
  open import AdamsStage using (Spots; module State)
  import ProbePlus
  import TwentyRelativeStage as Stage

  import PartialFifthOperation
  import RelativeThirdCoordinate
  import ProbeSixthRow

  module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open ProbePlus.On c e using (U⁺; project)
    module Over (X : Pointed₀) (o : Spots P3 42 X)
        (ready : State.Ready P3 42 X o 32)
        (presented : State.From.Presented P3 42 X o P2 R3 32)
        (r : Stage.At.Realization false X o ready presented) where
      module A = RelativeThirdCoordinate.Over false X o using (module C; m; reads; t)
      module P = PartialFifthOperation.Over false X o ready presented r using (module At-map)
      module R = ProbePlusNormalization.On.Over c e X o ready presented using (module For)

      module Given (g : U⁺ →∙ A.C.next)
        (base : coHomFun∙ 60 g ∣ A.m ∣₂ ≡ coHomFun∙ 60 project C.augmented)
        (a : ∣ fst (r (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46)
        (b : ∣ fst (r (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
        (d : ∣ fst (r (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
        (f : ∣ fst (r (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60) where
        module N = R.For r g a d f using (change; fifth; normalized; preserves)
        open N public using (normalized; change; fifth; preserves)
        module B = P.At-map U⁺ normalized using (Inputs; Result; obtain)

        abstract
          all : B.Inputs
          all = preserves 46 (16 , refl) ∣ fst (r (0 , tt)) ∣₂ ∙ a ,
            preserves 53 (9 , refl) ∣ fst (r (1 , tt)) ∣₂ ∙ b ,
            preserves 55 (7 , refl) ∣ fst (r (2 , tt)) ∣₂ ∙ d ,
            preserves 60 (2 , refl) ∣ fst (r (3 , tt)) ∣₂ ∙ f , fifth

          bottom : coHomFun∙ 60 normalized ∣ A.m ∣₂ ≡ coHomFun∙ 60 project C.augmented
          bottom = preserves 60 (2 , refl) ∣ A.m ∣₂ ∙ base

          top : coHomFun∙ 63 normalized ∣ A.t ∣₂ ≡ coHomFun∙ 63 project C.a
          top = cong (coHomFun∙ 63 normalized) A.reads
            ∙ SqRed⁺-natural 61 2 normalized (SqRed⁺ 60 1 ∣ A.m ∣₂)
            ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 normalized ∣ A.m ∣₂
              ∙ cong (SqRed⁺ 60 1) bottom ∙ sym (SqRed⁺-natural 60 1 project C.augmented)
              ∙ cong (coHomFun∙ 61 project) ProbeSixthRow.first)
            ∙ sym (SqRed⁺-natural 61 2 project (SqRed⁺ 60 1 C.m))

          obtain : T.∥ B.Result ∥₁
          obtain = B.obtain all

open IsGroupHom

open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
open import TwentyRelativeDomain using () renaming (module I to Top)
open import StableProfiles using (P3; P2; R3)
open import AdamsStage using (Spots; module State)
import MarkedPartialLift
import ProbePlusMeasurements

import TwentyRelativeStage as Stage

-- Fix the three primary measurements on the partial reference.
module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlusMeasurements.On c e using (U⁺; project; character; marked)

  module Over (X : Pointed₀) (o : Spots P3 42 X)
      (ready : State.Ready P3 42 X o 32)
      (presented : State.From.Presented P3 42 X o P2 R3 32)
      (r : Stage.At.Realization false X o ready presented) where
    module M = MarkedPartialLift.Over.On X o ready presented r U⁺ character
      (coHomFun∙ 60 project C.augmented) (coHomFun∙ 63 project C.a) marked
      using (Good; Result; module Along; module J)
    open M public using (Good; Result; module J)
    open ProbeNormFifth.On.Over c e X o ready presented r using (module A)
    Input = Σ[ g ∈ (U⁺ →∙ A.C.next) ]
      (coHomFun∙ 60 g ∣ A.m ∣₂ ≡ coHomFun∙ 60 project C.augmented) ×
      (∣ fst (r (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46) × (∣ fst (r (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
      × (∣ fst (r (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55) × (∣ fst (r (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60)

    module Start (u : Input) where
      private
        low = snd (snd u)
      module N = ProbeNormFifth.On.Over.Given c e X o ready presented r
        (fst u) (fst (snd u)) (fst low) (fst (snd low)) (fst (snd (snd low))) (snd (snd (snd low)))
        using (normalized; all; bottom; top; module N)
      open M.Along N.normalized N.all N.bottom N.top public
        using (reference; marked-reference; over; obtain)

    abstract
      obtain : T.∥ Input ∥₁ → T.∥ Result ∥₁
      obtain = T.rec T.squash₁ Start.obtain
