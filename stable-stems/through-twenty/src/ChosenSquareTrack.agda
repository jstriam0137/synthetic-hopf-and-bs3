{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChosenSquareTrack where

-- Compare twice the octonionic square with the attaching map of
-- J₂(S¹⁵). Both have distinguished nullhomotopies on S¹⁸. Their
-- comparison descends because E³ on π₃₀(S¹⁵) is an equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (compEquiv)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import SuspensionComposition using (raise)
import IndexedSuspensions as I
import Cubical.HITs.SetTruncation as ST
open import JamesRimTrack using (lift-zero)
import JamesRimTrack as Rim
open import Cubical.Homotopy.Group.Base using (∙Π; 1Π; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedClasses using (normalize)
open import EtaStageBoundary using (module M; module K; j; w)
import BS3Seventh as BS³
import EighteenSquareTrack
import TripleTrackLift
import FifteenSquareLive
import FifteenSigmaDouble
import FifteenStablePassage
import SixteenHopfParity as H
open ST using (∣_∣₂)

sq = σ 6 ∘∙ σ 13
private
  module G = GroupStr (snd (π'Gr 28 (S₊∙ 15)))
  module Square = EighteenSquareTrack.At BS³.projection using (twice)
  module T = TripleTrackLift.Over normalize {28} {S₊∙ 15} using (module Pair; E; add)
  module Pass = FifteenStablePassage.At H.parity H.double using (fifteen)
  module R = Rim.At 28 (M.rim ∘∙ idfun∙ (S₊∙ 29)) using (filled; first; v)
open R public using (v; filled)

abstract
  marked : ∣ v ∣₂ ≡ ∣ w ∣₂
  marked = K.Previous.Previous.agrees ∣ idfun∙ _ ∣₂ ∙ cong ∣_∣₂ (∘∙-idˡ w)

  doubled : ∣ ∙Π sq sq ∣₂ ≡ ∣ w ∣₂
  doubled = cong (∣ sq ∣₂ G.·_) (sym (G.·IdR ∣ sq ∣₂))
    ∙ FifteenSigmaDouble.Given.product FifteenSquareLive.nonzero

private
  module Pair = T.Pair (∙Π sq sq) v using (choose)

  abstract
    -- Compare the two suspension towers one step at a time.
    track : (k : ℕ) →
      I.Maps.pack (Stem.index 7 k) (suc (k + 7)) (σ k) ≡
      I.Maps.pack (suc k + 14) (suc k + 7) (raise 14 7 (suc k) BS³.projection)
    track 0 = refl
    track (suc k) = cong I.Maps.step (track k)

    upper : T.E sq ≡ σ 9 ∘∙ σ 16
    upper = cong (suspMap 30) (cong (suspMap 29) (suspend-composite-at 21 28 (σ 6) (σ 13))
        ∙ suspend-composite-at 22 29 (σ 7) (σ 14))
      ∙ suspend-composite-at 23 30 (σ 8) (σ 15)

    twice : T.E (∙Π sq sq) ≡ 1Π
    twice = T.add sq sq ∙ cong₂ ∙Π upper upper
      ∙ Square.twice (σ 9) (σ 16)
        (I.Maps.unpack 24 17 (σ 9) (raise 14 7 10 BS³.projection) (track 9))
        (I.Maps.unpack 31 24 (σ 16) (raise 14 7 17 BS³.projection) (track 16))

abstract
  chosen : ST.∥ ∙Π sq sq ≡ v ∥₂
  chosen = Pair.choose (snd (compEquiv (fst Pass.fifteen) (fst (Stem.step 15 0))))
    (doubled ∙ sym marked) (twice ∙ sym (lift-zero 30 (lift-zero 29 R.first)))
