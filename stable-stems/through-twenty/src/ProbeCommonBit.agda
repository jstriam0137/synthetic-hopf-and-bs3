{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCommonBit where

-- A common class and a measured nullhomotopy on the smaller fibre
-- suffice to match fifth-stage labels. The actual lifts may vary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import SuspendedProjectiveClass using (K)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

private module Obstruction where
  -- The ambiguity of the test is exactly the degree-59 reading on W.
  -- In particular the unnormalized ambiguity cannot be discarded.

  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order using (_<_)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
  open import AdamsTerms using (H; module At)

  private module ProbeTrackEvaluation where
    -- In the fifth boundary only the degree-59 track affects the
    -- reading. The two middle Steenrod words must be taken together.

    private module TrackTerms where
      -- The two low terms of the fifth boundary disappear under the
      -- product character, before passing to either of the two fibres.

      private module SuspendedExcess where
        -- On a k-fold suspension the unstable bound is the original degree.
        import Cubical.HITs.SetTruncation as ST
        open IsGroupHom

        open import SuspendedProjectiveClass using (unstable)
        open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-standard-suspension)
        open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
        open import SuspendedUniversalClass using (module From)

        module On (B : Pointed₀) where
          open From B using (U)
          abstract
            vanishes : (k n i : ℕ) → n < i → (u : fst (H (U k) (k + n))) →
              SqRed⁺ (k + n) i u ≡ 0ₕ∙ ((k + n) + i)
            vanishes zero n i p = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (unstable n i p u)
            vanishes (suc k) n i p u = cong (SqRed⁺ (suc (k + n)) i) (sym (S.up-down {A = U k} u))
              ∙ SqRed⁺-standard-suspension (k + n) i (fst S.down u)
              ∙ cong (fst R.up) (vanishes k n i p (fst S.down u)) ∙ pres1 (snd R.up)
              where
              module S = Suspension ℤ/2 (k + n)
              module R = Suspension ℤ/2 ((k + n) + i)

      open IsGroupHom

      open import TowerProbe using (G; P; ip; iv)
      open import TowerProbeBase using (B)

      import SingleEMBasis
      import ProbeBlend as Mix
      import TowerProbeLines as A
      import TowerProbeSecond as V

      module Terms (Y : Pointed₀) where
        module D = AbGroupStr (snd (H Y 63))
        low : fst (H Y 45) → fst (H Y 63)
        low z = SqRed⁺ 51 12 (SqRed⁺ 45 6 z) D.+ SqRed⁺ 48 15 (SqRed⁺ 45 3 z)
        middle : fst (H Y 54) → fst (H Y 63)
        middle z = SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 z)) D.+ SqRed⁺ 55 8 (SqRed⁺ 54 1 z)

        abstract
          small : (z : fst (H Y 45)) → SqRed⁺ 45 6 z ≡ 0ₕ∙ 51 → SqRed⁺ 45 3 z ≡ 0ₕ∙ 48 →
            low z ≡ 0ₕ∙ 63
          small z a b = cong₂ D._+_
            (cong (SqRed⁺ 51 12) a ∙ pres1 (snd (SqRed⁺Hom 51 12)))
            (cong (SqRed⁺ 48 15) b ∙ pres1 (snd (SqRed⁺Hom 48 15))) ∙ D.+IdL _
          at-zero : middle (0ₕ∙ 54) ≡ 0ₕ∙ 63
          at-zero = cong₂ D._+_
            (cong (SqRed⁺ 57 6) (cong (SqRed⁺ 55 2) a ∙ pres1 (snd (SqRed⁺Hom 55 2)))
              ∙ pres1 (snd (SqRed⁺Hom 57 6)))
            (cong (SqRed⁺ 55 8) a ∙ pres1 (snd (SqRed⁺Hom 55 8))) ∙ D.+IdL _
            where
            a : SqRed⁺ {A = Y} 54 1 (0ₕ∙ 54) ≡ 0ₕ∙ 55
            a = pres1 (snd (SqRed⁺Hom {A = Y} 54 1))

      module Along {Y Z : Pointed₀} (f : Y →∙ Z) where
        module D = AbGroupStr (snd (H Y 63))
        private r = coHomHom∙ {G = ℤ/2} 63 f
        abstract
          low : (z : fst (H Z 45)) → fst r (Terms.low Z z) ≡ Terms.low Y (coHomFun∙ 45 f z)
          low z = pres· (snd r) _ _ ∙ cong₂ D._+_
            (SqRed⁺-natural 51 12 f (SqRed⁺ 45 6 z) ∙ cong (SqRed⁺ 51 12) (SqRed⁺-natural 45 6 f z))
            (SqRed⁺-natural 48 15 f (SqRed⁺ 45 3 z) ∙ cong (SqRed⁺ 48 15) (SqRed⁺-natural 45 3 f z))
          middle : (z : fst (H Z 54)) → fst r (Terms.middle Z z) ≡ Terms.middle Y (coHomFun∙ 54 f z)
          middle z = pres· (snd r) _ _ ∙ cong₂ D._+_
            (SqRed⁺-natural 57 6 f (SqRed⁺ 55 2 (SqRed⁺ 54 1 z))
              ∙ cong (SqRed⁺ 57 6) (SqRed⁺-natural 55 2 f (SqRed⁺ 54 1 z) ∙ cong (SqRed⁺ 55 2) q))
            (SqRed⁺-natural 55 8 f (SqRed⁺ 54 1 z) ∙ cong (SqRed⁺ 55 8) q)
            where
            q : coHomFun∙ 55 f (SqRed⁺ 54 1 z) ≡ SqRed⁺ 54 1 (coHomFun∙ 54 f z)
            q = SqRed⁺-natural 54 1 f z

      private
        module S = SuspendedExcess.On B
        module F = AbGroupStr (snd Scalars)
        abstract
          projective : (z : fst (H P 45)) → Terms.low P z ≡ 0ₕ∙ 63
          projective z = Terms.small P z (S.vanishes 43 2 6 (3 , refl) z) (S.vanishes 43 2 3 (0 , refl) z)
          binary : (z : fst (H (K 51) 45)) → Terms.low (K 51) z ≡ 0ₕ∙ 63
          binary z = Terms.small (K 51) z
            (cong (SqRed⁺ 45 6) gap ∙ pres1 (snd (SqRed⁺Hom 45 6)))
            (cong (SqRed⁺ 45 3) gap ∙ pres1 (snd (SqRed⁺Hom 45 3)))
            where
            open import Cubical.Homotopy.Connected using (isConnectedSubtr)
            gap : z ≡ 0ₕ∙ 45
            gap = isContr→isProp (SingleEMBasis.below (K 51) 45 (isConnectedSubtr 47 5 (isConnectedEM 51))) z (0ₕ∙ 45)
      abstract
        first : (z : fst (H G 45)) → fst Mix.χ₀ (Terms.low G z) ≡ false
        first z = cong₂ F._+_
          (cong (fst A.χ) (Along.low ip z ∙ projective _) ∙ pres1 (snd A.χ))
          (cong (fst V.χv) (Along.low iv z ∙ binary _) ∙ pres1 (snd V.χv))
        second : (z : fst (H G 54)) → fst Mix.χ₀ (Terms.middle G z) ≡ false
        second z = cong₂ F._+_
          (cong (fst A.χ) (Along.middle ip z ∙ cong (Terms.middle P) (A.gap54 _) ∙ Terms.at-zero P) ∙ pres1 (snd A.χ))
          (cong (fst V.χv) (Along.middle iv z) ∙ V.second _)

    open IsGroupHom

    open import TowerProbeEquations using (module C; module I)
    open import TowerProbe using (G)
    import ProbeBlend
    import RelativeFifthRow
    import ProbePlusMeasurements
    import ProbeLowTrackCover

    module General (U⁺ : Pointed₀) (project : U⁺ →∙ G)
      (character : AbGroupHom (H U⁺ 63) Scalars)
      (bockstein : (t : fst (H U⁺ 62)) → fst character (SqRed⁺ 62 1 t) ≡ false)
      (onto45 : isSurjective (coHomHom∙ {G = ℤ/2} 45 project))
      (onto54 : isSurjective (coHomHom∙ {G = ℤ/2} 54 project))
      (reads⁺ : (x : fst (H G 63)) → fst character (coHomFun∙ 63 project x) ≡ fst ProbeBlend.χ₀ x) where
      module T₀ = RelativeFifthRow.On U⁺
      open T₀ using (Tracks; read; tracks)
      open T₀.Tracks using (at₃)
      private
        module A = AbGroupStr (snd (H U⁺ 63))
        module B = AbGroupStr (snd Scalars)
        open TrackTerms.Terms U⁺ using (low; middle)
        abstract
          first : (z : fst (H U⁺ 45)) → fst character (low z) ≡ false
          first z = T.rec (B.is-set _ _) (λ { (v , t) → cong (fst character)
            (cong low (sym t) ∙ sym (TrackTerms.Along.low project v)) ∙ reads⁺ (TrackTerms.Terms.low G v) ∙ TrackTerms.first v }) (onto45 z)
          second : (z : fst (H U⁺ 54)) → fst character (middle z) ≡ false
          second z = T.rec (B.is-set _ _) (λ { (v , t) → cong (fst character)
            (cong middle (sym t) ∙ sym (TrackTerms.Along.middle project v)) ∙ reads⁺ (TrackTerms.Terms.middle G v) ∙ TrackTerms.second v }) (onto54 z)
          tail : (u v : fst (H U⁺ 63)) → fst character u ≡ false → fst character v ≡ false →
            fst character (u A.+ v) ≡ false
          tail u v p q = pres· (snd character) u v ∙ cong₂ B._+_ p q
          collapse : (u v z : fst (H U⁺ 63)) → fst character u ≡ false → fst character z ≡ false →
            fst character (u A.+ (v A.+ z)) ≡ fst character v
          collapse u v z p q = pres· (snd character) u (v A.+ z) ∙ cong₂ B._+_ p
            (pres· (snd character) v z ∙ cong (fst character v B.+_) q ∙ B.+IdR _) ∙ B.+IdL _
      abstract
        evaluate : (z : Tracks) → fst character (read z) ≡ fst character (SqRed⁺ 59 4 (at₃ z))
        evaluate (tracks a b u d) = cong (fst character)
          (cong (λ w → SqRed⁺ 62 1 d A.+ (SqRed⁺ 59 4 u A.+ w))
            (A.+Assoc (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 b))) (SqRed⁺ 55 8 (SqRed⁺ 54 1 b)) (low a)))
          ∙ collapse (SqRed⁺ 62 1 d) (SqRed⁺ 59 4 u) (middle b A.+ low a) (bockstein d) (tail (middle b) (low a) (second b) (first a))

    module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
      open ProbePlusMeasurements.On c e using (U⁺; character; project; bockstein; reads⁺)
      open ProbeLowTrackCover.On c e using (onto45; onto54)
      open General U⁺ project character bockstein onto45 onto54 reads⁺ public using (evaluate)

  open IsGroupHom

  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
  open import ChosenProbe using (c; reads)
  open import ThreeCellLines using (third)
  open import ThreeCellNormalized using (D)
  open import ProbeMeasuredLine using (module L)

  import ProbePlusMeasurements
  import ProbeMeasuredLine
  import ProbeWideSelect
  import ProbeWideMark as W
  import RelativeFifthRow

  module P = ProbePlusMeasurements.On c reads using (U⁺; character; agrees)
  open P using (U⁺)
  module R = RelativeFifthRow.On U⁺
  open R using (Tracks; tracks; read)
  open R.Tracks using (at₃)
  open ProbeMeasuredLine.Over c reads using (χ)
  private
    module A = ProbeWideSelect.For (fst P.character) P.agrees
    module F = AbGroupStr (snd Scalars)

  test : AbGroupHom (H U⁺ 59) Scalars
  test = compGroupHom (coHomHom∙ 59 W.to-U) W.character

  turn : Tracks
  turn = tracks (0ₕ∙ 45) (0ₕ∙ 54) ∣ ProbeWideSelect.source ∣₂ (0ₕ∙ 62)

  abstract
    evaluates : (z : Tracks) → fst P.character (read z) ≡ fst test (at₃ z)
    evaluates z = ProbeTrackEvaluation.On.evaluate c reads z ∙ sym (A.reads⁺ (at₃ z))
    result : (z : Tracks) → fst χ (read z) ≡ L.scale third (fst test (at₃ z))
    result z = cong (L.scale third) (evaluates z)

    positive : fst χ (read turn) ≡ third
    positive = result turn ∙ cong (L.scale third) ProbeWideSelect.live

    clear : (z : Tracks) → fst test (at₃ z) ≡ false → isInKer χ (read z)
    clear z p = result z ∙ cong (L.scale third) p

    rotation : (z : Tracks) (x : fst (H W.W 52)) (y : fst (H W.W 53)) →
      coHomFun∙ 59 W.to-U (at₃ z) ≡ SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
        (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x) → isInKer χ (read z)
    rotation z x y p = clear z (cong (fst W.character) p ∙ W.kills x y)

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import StableTower using (T₁₂)
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W; to-U; character)
import ProbePlusMeasurements
open import ThreeCellNormalized using (D)
open import ThreeCellLines using (third)
import RelativeFifthRow
import TwentyRelativeCoordinates
import PartialFifthOperation as Partial
import ProbeReferenceLabel
import ProbeStableCalibration
import PointedWedge
import ProbeMeasuredLine
open ProbeMeasuredLine.Over c reads using (χ)
module W₀ = PointedWedge.On D Obstruction.P.U⁺ using (W)
module Row₀ = RelativeFifthRow.On W₀.W using (Tracks; module Tracks)
import TwentyRelativeMatch
import ProbePartialReference as Ref
import MarkedSectionComparison

import ProbeCommonBase

import ProbeContext

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)
  open TwentyRelativeCoordinates.Over false X₃ o₃ ready presented using (t)
  open ProbeCommonBase.Over tower using (Common)
  module At (u : Common) where
    module Side (v : Realization) = ProbeCommonBase.Over.At.Side tower u v
      using (Full; module A; module For)
    open ProbeCommonBase.Over.At tower u using (g; z)
    module Pair (v v′ : Realization) (f f′ : Y →∙ Y) (θ : Y →∙ Y)
        (e : f′ ≡ θ ∘∙ f) where
      module C = TwentyRelativeMatch.Over.Pair false X₃ o₃ (λ i → fst (v i)) (λ i → fst (v′ i)) θ
        using (Matches; module Matches)
      module A = Side.A v
      module B = Side.A v′
      module P₀ = Partial.Over.A.S false X₃ o₃ ready presented v using (next; projection)
      module P₁ = Partial.Over.A.S false X₃ o₃ ready presented v′ using (next; projection)
      module Given (h : C.Matches)
          (a : Side.Full v) (a′ : Side.Full v′)
          (b : Side.For.Trial v f a) (b′ : Side.For.Trial v′ f′ a′) where
        module I = Side.For v f a using (trial; label)
        module J = Side.For v′ f′ a′ using (trial; label)
        module K₀ = MarkedSectionComparison.At.Given.Pair to-U character g z
          (fst (snd (snd u))) (snd (snd (snd u))) A.q B.q f f′ θ e (fst b) (fst b′) using (square)
        module On (x : D →∙ P₀.next) (y : D →∙ P₁.next)
            (same : P₁.projection ∘∙ y ≡ θ ∘∙ (P₀.projection ∘∙ x))
            (bottom : coHomFun∙ 63 (P₀.projection ∘∙ x) ∣ t ∣₂ ≡ third) where
          module L = ProbeReferenceLabel.On.Over.For.With c reads X₃ o₃ ready presented v a (I.trial b)
            using (j; second; base; bit)
          module N = ProbeReferenceLabel.On.Over.For.With c reads X₃ o₃ ready presented v′ a′ (J.trial b′)
            using (j)
          module Z = ProbeStableCalibration.Over.For.Inputs tower v v′ χ θ h x y L.j N.j
            same K₀.square L.second bottom L.base L.bit using (path; Tracks; obtain; restrict)
          module Q = ProbeStableCalibration.Over.For.Inputs.AtReading tower v v′ χ θ h x y L.j N.j
            same K₀.square L.second bottom L.base L.bit a a′
            (fst (snd (snd b))) (fst (snd (snd b′))) (snd (snd (snd b))) (snd (snd (snd b′))) using (iff)
          Left : Type
          Left = coHomFun∙ 63 x (fst a) ≡ I.label b
          Right : Type
          Right = coHomFun∙ 63 y (fst a′) ≡ J.label b′
          private
            Result : Type
            Result = (Left → Right) × (Right → Left)
            prop : isProp Result
            prop = isProp× (isPropΠ (λ _ → squash₂ _ _)) (isPropΠ (λ _ → squash₂ _ _))
            module With (r : fst (v (3 , tt)) ≡ fst (v′ (3 , tt)) ∘∙ θ) where
              module V = MarkedSectionComparison.At.Given.Pair.With.On to-U character g z
                (fst (snd (snd u))) (snd (snd (snd u))) A.q B.q f f′ θ e (fst b) (fst b′) (λ s i → fst (r i) s)
                (A.ι ∘∙ x) (B.ι ∘∙ y) Z.path using (clear)
              abstract
                clear : (w : Row₀.Tracks) → Z.Tracks w → fst Obstruction.test (Obstruction.R.Tracks.at₃ (Z.restrict w)) ≡ false
                clear w p = V.clear (Row₀.Tracks.at₃ w) (fst (snd (snd p)))
                result : Result
                result = T.rec prop (λ { (w , p) → Q.iff w p (Obstruction.clear (Z.restrict w) (clear w p)) }) Z.obtain
          abstract
            agree : (Left → Right) × (Right → Left)
            agree = T.rec prop With.result (Iso.fun ST.PathIdTrunc₀Iso (sym (C.Matches.row3 h)))
