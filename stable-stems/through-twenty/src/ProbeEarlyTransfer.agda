{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeEarlyTransfer where

-- Carry a chosen partial section between normalized references
-- that represent the same early pair on W′.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import ProbeWideMark using (W; to-U)
open import ProbeProjectiveRestriction using (W′; restrict)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProbeNinthComparison
import FibreLiftTracks

private module ProbeFrontTrack where
  -- A section with a specified reading can be carried across an
  -- alignment. Both the bit in degree 59 and all the readings in
  -- degree 63 are retained.

  import MarkedLowStage
  import ProbeFrontObservation

  open import ProbeContext using (U⁺; module Reading)

  module Over (tower : T₁₂) where
    open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

    open MarkedLowStage.Over X₃ o₃ using (cut; module C)
    open ProbeFrontObservation.Over tower using (Across; target; Reach; module At)
    open ProbeNinthComparison.Over tower using (Hit; Core; module Change)
    module With (reach : Reach) (v : Realization) where
      module A = At reach v using (module By; module V; Choice; Ready)

      module D = ProbeNinthComparison.Over.With tower v using (q; module At; module K₀)
      open D.K₀ using (F; base)
      z : Y →∙ K 60
      z = fst (v (3 , tt))
      Bit : (U⁺ →∙ Y) → Type
      Bit g = fst Reading.character (coHomFun∙ 63 g (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂)) ≡ false
      module Side (c₀ : A.Choice) (g : U⁺ →∙ Y) (p : Across g) (e : A.Ready g p) where
        module B = A.By.At-map c₀ g p e using (silent; common; mark; Null; data₀; computes)
        module S = FibreLiftTracks.At D.q g using (Section; map; over)
        third : S.Section → B.Null
        third h w i = fst h (fst to-U w) i (3 , tt)
        score : S.Section → Bool
        score h = fst B.mark (third h)
      module Compare (hit : Hit) (c₀ : A.Choice)
          (g g′ : U⁺ →∙ Y) (p : Across g) (p′ : Across g′)
          (e : A.Ready g p) (e′ : A.Ready g′ p′)
          (m : (x : typ U⁺) → Core (fst g x) (fst g′ x))
          (fifth : ∣ fst (v (5 , tt)) ∘∙ g′ ∣₂ ≡ 0ₕ∙ 63)
          (bit : Bit g) (bit′ : Bit g′) where
        module L = Side c₀ g p e using (module B; module S; score; third)
        module R₁ = Side c₀ g′ p′ e′ using (module B; module S; score; third)
        private
          module Z = D.At hit g g′ m fifth bit bit′ using (along; module Test)
          read : (y : typ F) (w : typ W) → base y ≡ target w → A.V.Total
          read y w d = A.By.view c₀ (fst y) w d (λ i → snd y i (3 , tt))
        Match : Type
        Match = (y : typ W′) → let w = fst restrict y in
          PathP (λ i → Z.along (fst to-U w) i ≡ target w) (p w) (p′ w)
        module From (h : Match) (quiet : Change.Quiet g g′ m) (a : L.S.Section) where
          private
            module J = Z.Test (to-U ∘∙ restrict) {T = A.V.Total} A.V.level (λ y → target (fst restrict y))
              (λ y → p (fst restrict y)) (λ y → p′ (fst restrict y)) h quiet (λ b y → read b (fst restrict y)) a
              using (Result; High; Low; obtain)
          Result : Type
          Result = Σ[ b ∈ R₁.S.Section ] (L.score a ≡ R₁.score b) × J.High b
          abstract
            equal : (b : R₁.S.Section) → J.Low b → L.score a ≡ R₁.score b
            equal b d = L.B.computes (L.third a)
              ∙ A.V.same (L.B.data₀ (L.third a)) (R₁.B.data₀ (R₁.third b)) d
              ∙ sym (R₁.B.computes (R₁.third b))
            obtain : T.∥ Result ∥₁
            obtain = T.map (λ { (b , d , s) → b , equal b d , s }) J.obtain

open import ProbeTopMismatch using (connected) renaming (A to Tail)

import ProbeEarlyPair

import ProbeEarlyAlignment

open import Cubical.Data.Sum.Base using (inl)

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (Realization; Y)

  open ProbeEarlyPair.Over tower using (Pair; first; last; Reach; view; module At-test; module Side)
  open ProbeNinthComparison.Over tower using (Hit)
  module With (reach : Reach) (a : Pair) (v : Realization) where
    module A = ProbeFrontTrack.Over.With tower reach v
      using (module A; module D; module Side; module Compare; Bit)
    open A.A public using (Choice)
    open A.D using (q)
    open A.D.K₀ using (F)
    open At-test reach using (Details)
    open At-test.At-row reach v using (Final)

    module On (c₀ : Choice) (g : U⁺ →∙ Y) (d : Details a (view g)) where
      module J = A.Side c₀ g (fst d) (fst (snd d)) using (module B; module S; score; third)
      open J public using (score; third; module S; module B)

    module Compare (hit : Hit) (c₀ : Choice) (g g′ : U⁺ →∙ Y)
        (d : Details a (view g)) (d′ : Details a (view g′))
        (f : Side.Fifth v g′) (b : A.Bit g) (b′ : A.Bit g′)
        (h : FibreLiftTracks.At.Section q g) where
      module L = On c₀ g d
      module R₀ = On c₀ g′ d′
      Result = Σ[ k ∈ R₀.S.Section ] (L.score h ≡ R₀.score k) ×
        ((u : fst (H F 63)) → fst Reading.character (coHomFun∙ 63 (R₀.S.map k) u)
          ≡ fst Reading.character (coHomFun∙ 63 (L.S.map h) u))
      private
        module D = ProbeEarlyAlignment.Over.At.Given tower reach a g g′ d d′ using (module Along; e)
        module Given (z : last g ≡ last g′) where
          module Z = D.Along z using (u; matches; quiet)
          module C = A.Compare.From hit c₀ g g′ (fst d) (fst d′) (fst (snd d)) (fst (snd d′))
            Z.u f b b′ Z.matches Z.quiet h using (obtain)
          abstract
            carries : T.∥ Result ∥₁
            carries = C.obtain
      abstract
        obtain : T.∥ last g ≡ last g′ ∥₁ → T.∥ Result ∥₁
        obtain = T.rec T.squash₁ Given.carries

        complete : Side.Pinned v g → Side.Pinned v g′ → T.∥ Result ∥₁
        complete j j′ = obtain (ProbeEarlyAlignment.Over.At-map.tags tower v v
          ((refl , refl , refl , refl) , T.∣ inl refl ∣₁) g g′ j j′ D.e)
