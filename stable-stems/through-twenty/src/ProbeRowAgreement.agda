{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRowAgreement where

-- The common three-cell complex fixes the first four cohomology
-- classes and confines the last one to a specified coset.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import AdamsTerms using (H; module At)
import TwentyRelativeStage as Stage

private module ProbeMatchReadings where
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import AdamsStage using (Spots; module State)
  open import StableProfiles using (P2; P3; R3)
  open import TwentyRelativeDomain
  import TwentyRelativeRestriction as Base
  import AdamsContraction as Chain'

  private module TwentyRelativeAgree where
    -- A common reference fixes the degree-60 observation and the
    -- degree-63 observation modulo Sq³m.
    open IsGroupHom

    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Data.Sum.Base using (_⊎_)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
    import BinaryJoinedLines as Join
    import BinaryLineKernel as Line
    import TwentyRelativeCoordinates as Read
    open ST using (∣_∣₂)

    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import ThreeCellNormalized using (D; bottom; live; x; η₆₀; null₂)
    open import ThreeCellLines using (third; top-live; top-class)
    import HopfReader
    import SqThreeFromTwo
    import TwentyRelativeVariation as Variation

    module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
      (ready : State.Ready P3 42 X o 32)
      (presented : State.From.Presented P3 42 X o P2 R3 32)
      (sq : HopfReader.At.Detects 61 2 62 (suspMap 60 η₆₀)) where
      module A = Stage.At l X o ready presented using (Realization)
      module C = On l X o using (next)
      module Z = Read.Over l X o ready presented using (m; t)
      private
        module Vary = Variation.Over l X o ready presented using (module AtPair; module U₃; module U₄; module U₅)
        Y = C.next
        module V₃ = AbGroupStr (snd (H Y 60))
        module V₅ = AbGroupStr (snd (H Y 63))
        module W₃ = AbGroupStr (snd (H D 60))
        module W₅ = AbGroupStr (snd (H D 63))

      module Inputs (v w : A.Realization) (a : D →∙ C.next)
        (read : ∣ Z.m ∘∙ a ∣₂ ≡ ∣ x ∣₂) (hi : ∣ Z.t ∘∙ a ∣₂ ≡ third) where
        private
          module P = Vary.AtPair v w using (row3; row5)
          f = coHomHom∙ {G = ℤ/2} 60 a
          g = coHomHom∙ {G = ℤ/2} 63 a
          a₃ = ∣ fst (v (3 , tt)) ∣₂
          b₃ = ∣ fst (w (3 , tt)) ∣₂
          a₅ = ∣ fst (v (5 , tt)) ∣₂
          b₅ = ∣ fst (w (5 , tt)) ∣₂

          abstract
            nonzero : ¬ isInKer f ∣ Z.m ∣₂
            nonzero p = live (cong (coHomFun∙ 60 bottom) (sym read ∙ p)
              ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 60 bottom)))

            upper : ¬ isInKer g ∣ Z.t ∣₂
            upper p = top-live sq (sym (top-class sq) ∙ sym hi ∙ p)

            off : isInKer g (SqRed⁺ 60 3 ∣ Z.m ∣₂)
            off = SqRed⁺-natural 60 3 a ∣ Z.m ∣₂ ∙ cong (SqRed⁺ 60 3) read
              ∙ SqThreeFromTwo.third {X = D} 60 ∣ x ∣₂ (cong ∣_∣₂ null₂)

        abstract
          same₃ : ∣ fst (v (3 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 60 → ∣ fst (w (3 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 60 →
            a₃ ≡ b₃
          same₃ p q = Join.At.cancel (H Y 60) (At.red-two Y 60) a₃ b₃
            (Vary.U₃.detects f nonzero (a₃ V₃.+ b₃) P.row3
              (pres· (snd f) a₃ b₃ ∙ cong₂ W₃._+_ p q ∙ W₃.+IdL _))

          same₅ : ∣ fst (v (5 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 63 → ∣ fst (w (5 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 63 →
            T.∥ (a₅ V₅.+ b₅ ≡ 0ₕ∙ 63) ⊎ (a₅ V₅.+ b₅ ≡ SqRed⁺ 60 3 ∣ Z.m ∣₂) ∥₁
          same₅ p q = Vary.U₅.remove g off upper (a₅ V₅.+ b₅) P.row5
            (pres· (snd g) a₅ b₅ ∙ cong₂ W₅._+_ p q ∙ W₅.+IdL _)

  open IsGroupHom

  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Data.Sum.Base using (_⊎_)
  import Cubical.Data.Sum as Sum
  import TwentyFoldRead
  import TwentyRelativeMatch

  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  import BinaryJoinedLines as Join
  import BinaryLineKernel as Line
  import TwentyRelativeCoordinates as Read
  open ST using (∣_∣₂)

  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import ThreeCellNormalized using (D; x; η₆₀)
  open import ThreeCellLines using (third)
  import HopfReader
  import TwentyRelativeVariation as Variation

  -- A common test on the three-cell complex pins down the third
  -- reading and leaves at most the Sq³ ambiguity in the fifth.
  module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (sq : HopfReader.At.Detects 61 2 62 (suspMap 60 η₆₀)) where
    module A = Stage.At l X o ready presented using (Realization)
    module B = TwentyRelativeMatch.Over l X o using (Y; m; module Pair)
    private module Tgt = TwentyFoldRead.On l X o using (module C; read)
    open B using (Y; m)
    private
      module V₄ = AbGroupStr (snd (H Y 61))
      module V₅ = AbGroupStr (snd (H Y 63))

    module Inputs (v w : A.Realization) (a : D →∙ Y)
      (base : ∣ m ∘∙ a ∣₂ ≡ ∣ x ∣₂)
      (top : ∣ (I.s ∘∙ (On.q l X o ∘∙ On.projection l X o)) ∘∙ a ∣₂ ≡ third)
      (left₃ : ∣ fst (v (3 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 60)
      (left₅ : ∣ fst (v (5 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 63)
      (right₃ : ∣ fst (w (3 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 60)
      (right₅ : ∣ fst (w (5 , tt)) ∘∙ a ∣₂ ≡ 0ₕ∙ 63) where
      private
        r s : Spots Q 41 Y
        r i = fst (v i)
        s i = fst (w i)
        module G = TwentyRelativeAgree.Over.Inputs l X o ready presented sq v w a base top
          using (same₃; same₅)
        module P = Variation.Over.AtPair l X o ready presented v w using (row0; row1; row2; row4)
        b₄ = ∣ r (4 , tt) ∣₂
        c₄ = ∣ s (4 , tt) ∣₂
        b₅ = ∣ r (5 , tt) ∣₂
        c₅ = ∣ s (5 , tt) ∣₂
        first = SqRed⁺ 60 1 ∣ m ∣₂
        last = SqRed⁺ 60 3 ∣ m ∣₂

      abstract
          same : ∣ s (3 , tt) ∣₂ ≡ ∣ r (3 , tt) ∣₂
          same = sym (G.same₃ left₃ right₃)
          alternatives : T.∥ (c₅ ≡ b₅) ⊎ (c₅ ≡ b₅ V₅.+ last) ∥₁
          alternatives = T.map (Sum.map
            (λ e → sym (Join.At.cancel (H Y 63) (At.red-two Y 63) b₅ c₅ e))
            (λ e → sym (V₅.+IdL c₅) ∙ cong (V₅._+ c₅) (sym (At.red-two Y 63 b₅))
              ∙ sym (V₅.+Assoc b₅ b₅ c₅) ∙ cong (b₅ V₅.+_) e))
            (G.same₅ left₅ right₅)

          same₀ : ∣ r (0 , tt) ∣₂ ≡ ∣ s (0 , tt) ∣₂
          same₀ = P.row0
          same₁ : ∣ r (1 , tt) ∣₂ ≡ ∣ s (1 , tt) ∣₂
          same₁ = P.row1
          same₂ : ∣ r (2 , tt) ∣₂ ≡ ∣ s (2 , tt) ∣₂
          same₂ = P.row2

open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (squash₂)
open import StableTower using (T₁₂; x₃)
import StableTimeline
import TwentyRelativeDomain
open import Cubical.Foundations.HLevels using (isProp×)
import TwentyRelativeCoordinates
import ProbeAgreement

import TwentyRelativeCommon
import TwentyRelativeStart
open import HopfWitnesses using (suspended)

module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (t₃; X₃; o₃)
  ready = fst (snd (snd (x₃ t₃)))
  presented = snd (snd (snd (x₃ t₃)))
  open Stage.At false X₃ o₃ ready presented using (Realization)
  Y = TwentyRelativeDomain.On.next false X₃ o₃
  open TwentyRelativeStart.Over tower using (Start)
  open TwentyRelativeCoordinates.Over false X₃ o₃ ready presented using (m)
  private
    module J = AbGroupStr (snd (H Y 63))
    module C = TwentyRelativeCommon.Over tower using (Common; exists)

  module For (r s : Realization) where
    open ProbeAgreement.Over.For tower r s using (Low; Fifth; Agree)
    module Given (p : T.∥ Start r ∥₁) (q : T.∥ Start s ∥₁) where
      private
        module From (u : C.Common) where
          e = snd (snd (snd u))
          module S = ProbeMatchReadings.Over.Inputs false X₃ o₃ ready presented suspended
            r s (fst u) (fst (snd u)) (fst (snd (snd u)))
            (fst (e r p)) (snd (e r p)) (fst (e s q)) (snd (e s q))
            using (same₀; same₁; same₂; same; alternatives)
          abstract
            result : Low × Fifth
            result = (S.same₀ , S.same₁ , S.same₂ , S.same) , S.alternatives
      abstract
        agree : Agree
        agree = T.rec (isProp× (isProp× (squash₂ _ _) (isProp× (squash₂ _ _)
          (isProp× (squash₂ _ _) (squash₂ _ _)))) T.squash₁) From.result C.exists
