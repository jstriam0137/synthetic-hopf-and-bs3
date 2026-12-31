{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ChosenEtaSixteen where

-- The chosen track fixes a stage member. The usual Hopf calculation
-- then gives a specified member on S¹⁶ with James invariant η.

private module ChosenEtaStage where
  -- With the comparison track fixed, choose the smaller bracket
  -- ⟨jσ²,2,η⟩ in J₂(S¹⁵). Its remaining ambiguity is σ²π₂ = 0.
  -- The resulting class lies in the bracket detecting the Hopf value.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST

  private module TripleStageSelect where
    -- A choice of the double of a composite in the fibre, together
    -- with vanishing of the right ambiguity, suffices to select a
    -- member of the larger Toda bracket.
    open import Cubical.Foundations.HLevels using (isSetΣ)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.HITs.Susp using (Susp∙)
    open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π∘∙; ∙Π-rUnit; 1Π)
    import TodaFirstFactor
    open ST using (∣_∣₂)

    module At {n : ℕ} {Y Z X U : Pointed₀} (j : Z →∙ X) (f : Y →∙ Z)
        (a : S₊∙ (suc n) →∙ Y) (h : U →∙ S₊∙ (suc n))
        (v : S₊∙ (suc n) →∙ Z) (filled : j ∘∙ v ≡ const∙ _ _) where
      private
        s = idfun∙ (S₊∙ (suc n))
        sq = f ∘∙ a
      d = ∙Π s (∙Π s 1Π)
      module A = TodaFirstFactor.At (j ∘∙ f) a d h using (module Fixed; module L; module R)

      private
        abstract
          twice : sq ∘∙ d ≡ ∙Π sq sq
          twice = cong (sq ∘∙_) (cong (∙Π s) (∙Π-rUnit s))
            ∙ ∙Π∘∙ n s s sq ∙ cong₂ ∙Π (∘∙-idˡ sq) (∘∙-idˡ sq)

          left : ∙Π sq sq ≡ v → A.L.LeftNull
          left p = cong (_∘∙ d) (∘∙-assoc j f a) ∙ ∘∙-assoc j sq d
            ∙ cong (j ∘∙_) (twice ∙ p) ∙ filled

      module Given (right : T.∥ A.L.RightNull ∥₁)
        (kills : (z : Susp∙ (typ U) →∙ S₊∙ (suc n)) →
          ∣ ((j ∘∙ f) ∘∙ a) ∘∙ z ∣₂ ≡ ∣ const∙ (Susp∙ (typ U)) X ∣₂) where
        private module Choice (p : ∙Π sq sq ≡ v) = A.Fixed (left p) right kills
        abstract
          selected : ST.∥ ∙Π sq sq ≡ v ∥₂ → A.R.Candidate
          selected = ST.rec {B = A.R.Candidate}
            (isSetΣ ST.squash₂ (λ _ → isProp→isSet T.squash₁))
            (λ p → Choice.value p , Choice.larger p)

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import StableStems.ClassicalLow using (first)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import LowProducts using (η)
  open import StemSeven.Cyclic120 using (module Chart)
  open import HigherStems.ScalarComposition using (degree; target-degree)
  open import EtaStageBoundary using (j)
  open import ChosenSquareTrack using (v; sq; filled; chosen)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  import SixteenUpperKernels as Kernel
  import SixteenSigmaEta as Q

  open ST using (∣_∣₂)
  open IsGroupHom

  f = σ 6
  a = σ 13
  d = degree 28 2
  g = a ∘∙ d
  h = η 26
  module Select = TripleStageSelect.At {n = 28} j f a h v filled using (module A; module Given)

  private
    abstract
      right : T.∥ d ∘∙ h ≡ const∙ _ _ ∥₁
      right = Iso.fun ST.PathIdTrunc₀Iso
        (target-degree (η 25) 2 ∙ Chart.period 1 _ (first 26) ∣ h ∣₂)

      zero : (z : S₊∙ 31 →∙ S₊∙ 29) → ∣ sq ∘∙ z ∣₂ ≡ 1π' 31
      zero z = Kernel.fifteen ∣ sq ∘∙ z ∣₂
        (cong ∣_∣₂ (suspend-composite-at 28 30 sq z
          ∙ cong (_∘∙ suspMap 30 z) (suspend-composite-at 21 28 f a))
          ∙ Q.R.Vanishing.zero Q.sq Q.zero ∣ suspMap 30 z ∣₂)

      kills : (z : S₊∙ 31 →∙ S₊∙ 29) → ∣ ((j ∘∙ f) ∘∙ a) ∘∙ z ∣₂ ≡ 1π' 31
      kills z = cong ∣_∣₂ (cong (_∘∙ z) (∘∙-assoc j f a) ∙ ∘∙-assoc j sq z)
        ∙ cong (fst (π'∘∙Hom 30 j)) (zero z)
        ∙ pres1 (snd (π'∘∙Hom 30 j))

  abstract
    selected : Select.A.R.Candidate
    selected = Select.Given.selected right kills chosen

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import PlaneComplement using (Plane)
open import StableStems.Range using (module Stem)
open import SeventeenSection using (A₁₆)
import EtaStarSixteen as Star

import FifteenSquareLive
import SixteenThroughSeventeen

chosen : Star.Output
chosen = Star.At.produce FifteenSquareLive.nonzero ChosenEtaStage.selected

module Given (stable : GroupEquiv Plane (Stem.G 16 0)) where
  module Charts = SixteenThroughSeventeen.Given stable using (module At; Four)
  thirty-two-sixteen : GroupEquiv Charts.Four A₁₆
  thirty-two-sixteen = Charts.At.chart chosen
