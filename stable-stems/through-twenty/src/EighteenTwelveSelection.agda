{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveSelection where

-- The first nullhomotopy is a suspension, hence its variation
-- is read by π₂₂(S¹¹). The factor 252 removes that variation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)

private module EighteenTwelveTrack where
  -- The marked relation 2σ₁₅²=W₁₅ comes with a chosen component
  -- of paths. Double it, using E³ on the track group to choose the
  -- remaining contraction of twice the attaching map.
  open import Cubical.Foundations.Equiv using (compEquiv)
  open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-lUnit; 1Π; π'Gr; 1π')
  open import StableStems.Range using (module Stem)
  open import SuspendedClasses using (normalize)
  open import EtaStageBoundary using (module M; w)
  open import ChosenSquareTrack using (sq; v; marked; chosen)
  open import JamesRimTrack using (lift-zero; module At)
  open import NegativeFourthMultiple using (four)
  import TripleTrackLift
  import FifteenStablePassage
  import SixteenHopfParity as H
  import SquareOrder
  open ST using (∣_∣₂)

  private
    module G = GroupStr (snd (π'Gr 28 (S₊∙ 15)))
    module T = TripleTrackLift.Over normalize {28} {S₊∙ 15} using (module Pair; E; add)
    module Pass = FifteenStablePassage.At H.parity H.double using (fifteen)
    module R = At 28 (M.rim ∘∙ idfun∙ (S₊∙ 29)) using (first)
    module Pair = T.Pair (∙Π v v) 1Π

    abstract
      twice : ∣ ∙Π v v ∣₂ ≡ 1π' 29
      twice = cong₂ G._·_ marked marked ∙ cong (∣ w ∣₂ G.·_) (sym (G.·IdR ∣ w ∣₂))
        ∙ SquareOrder.OddSquare.On.twice 12 98 refl

      raised : T.E (∙Π v v) ≡ T.E 1Π
      raised = let p = lift-zero 30 (lift-zero 29 R.first) in
        T.add v v ∙ cong₂ ∙Π p p ∙ ∙Π-lUnit _
        ∙ sym (lift-zero 30 (lift-zero 29 (lift-zero 28 refl)))

      contract : ST.∥ ∙Π v v ≡ 1Π ∥₂
      contract = Pair.choose (snd (compEquiv (fst Pass.fifteen) (fst (Stem.step 15 0)))) twice raised

  abstract
    selected : ST.∥ four sq ≡ 1Π ∥₂
    selected = ST.rec2 ST.squash₂ (λ p q → ∣ cong₂ ∙Π p p ∙ q ∣₂) chosen contract

private module SuspendedLeftBracket where
  -- For a fixed right contraction, we can restrict the first
  -- indeterminacy to suspensions by taking a suspended left track.
  import Cubical.Foundations.HLevels
  import Cubical.Data.Sigma
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  import HigherStems.TodaNullVariation as V
  import DiagonalNull
  import HigherStems.Toda as Toda
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)
  open IsGroupHom

  module At {n m : ℕ} {Y Z : Pointed₀}
      (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y) (h : S₊∙ (suc m) →∙ S₊∙ (suc (suc n))) where
    F = suspFun∙ (fst f)
    G = suspFun∙ (fst g)
    module B = Toda.Bracket F G h using (Candidate; RightNull; from-choices)
    module A = V.Adjunct (S₊∙ (suc n)) Z
    D = π'Gr (suc (suc n)) (Susp∙ (typ Z))
    C = π'Gr (suc m) (Susp∙ (typ Z))
    E = suspMapπ'Hom {A = Z} (suc n)
    pre = Pre.With.At.by h (Susp∙ (typ Z))

    module With (kill : (u : fst (π'Gr (suc n) Z)) → isInKer pre (fst E u))
        (left : T.∥ f ∘∙ g ≡ const∙ _ _ ∥₁) where
      private
        module R = V.For F G h using (left-difference; left-variation)
        v : (f ∘∙ g ≡ const∙ _ _) → B.RightNull → B.Candidate
        v p q = B.from-choices (DiagonalNull.lift f g p , q)

        abstract
          same : (p r : f ∘∙ g ≡ const∙ _ _) (q : B.RightNull) → v p q ≡ v r q
          same p r q = Cubical.Data.Sigma.Σ≡Prop (λ _ → T.squash₁)
            (R.left-variation (DiagonalNull.lift f g p) (DiagonalNull.lift f g r) q
              (cong ∣_∣₂ (cong (R.left-difference (DiagonalNull.lift f g p) (DiagonalNull.lift f g r) ∘∙_)
                 (Pre.With.to-normal h))
               ∙ cong (fst pre) (cong ∣_∣₂ (DiagonalNull.Pair.difference f g p r))
               ∙ presinv (snd pre) (fst E u) ∙ cong (GroupStr.inv (snd C)) (kill u)
               ∙ GroupTheory.inv1g C))
            where
            u : fst (π'Gr (suc n) Z)
            u = ∣ A.map (sym p ∙ r) ∣₂

          set : isSet B.Candidate
          set = Cubical.Foundations.HLevels.isSetΣ ST.squash₂ (λ _ → isProp→isSet T.squash₁)

      choose : ST.∥ B.RightNull ∥₂ → B.Candidate
      choose = ST.rec set (λ q → T.rec→Set set (λ p → v p q) (λ p r → same p r q) left)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import HigherStems.ScalarComposition using (degree)
open import LowProducts using (ν)
open import ThreeByThree using (send; Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicScale using (doubles)
open import EighteenElevenReading using (before-twice)
open import EighteenElevenShuffle using (module Q)
open EighteenTwelveTrack using (selected)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import NegativeFourthMultiple
import RightSuspension
import SuspensionComposition

import TodaLifting
import MarkedNullHopf
import StemSeven.EtaPre as Pre
open IsGroupHom

open import EighteenTwelveBracket public

private
  module N = NegativeFourthMultiple.At (σ 12) 63 using (before; last; move; null)
  module L = SuspendedLeftBracket.At (ν 6) (σ 5) N.last using (module B; module With; E; pre)
  module R = RightSuspension.Along 20 27 10 (σ 12) using (by; natural)
  module B = GroupStr (snd Q.L)
  module G = GroupStr (snd Q.G)
  module Swap = Natural.SameRightClass a b N.last (d ∘∙ c) using (member)
  module Shift = TodaLifting.Right a b d c using (member)

  abstract
    right : ST.∥ L.B.RightNull ∥₂
    right = ST.map (λ p → cong (_∘∙ N.last) (Pre.With.to-normal (σ 5)) ∙ N.null b p) selected

    period : (x : fst Q.L) → Period 252 Q.G (fst R.by x)
    period x =
      let u = fst R.by x
      in multiply Q.G u 2 126 ∙ cong (pos 2 ℤ[ Q.G ]·_)
        (multiply Q.G u 63 2
          ∙ cong (pos 63 ℤ[ Q.G ]·_)
            (sym (doubles Q.G 1 u) ∙ sym (pres· (snd R.by) x x)
              ∙ cong (λ z → ST.map (_∘∙ z) (x B.· x)) (sym (Pre.With.to-normal (σ 12))))
          ∙ before-twice x) ∙ rUnitℤ· Q.G (pos 2)

    killed : (x : fst Q.L) → isInKer L.pre (fst L.E x)
    killed x = N.before (S₊∙ 12) (fst L.E x)
      ∙ cong (GroupStr.inv (snd M)) (cong (pos 252 ℤ[ M ]·_) (sym (R.natural 1 x))
        ∙ send {n = 252} (SuspensionComposition.iterate 28 10 1) (fst R.by x) (period x))
      ∙ GroupTheory.inv1g M

    left : T.∥ ν 6 ∘∙ σ 5 ≡ const∙ _ _ ∥₁
    left = Iso.fun ST.PathIdTrunc₀Iso MarkedNullHopf.opposite

  module C = L.With killed left using (choose)

  abstract
    chosen : P.Candidate
    chosen =
      let x , p = C.choose right
          q = transport (λ i → Toda.Bracket.Member
            (Pre.With.to-normal (ν 6) i) (Pre.With.to-normal (σ 5) i) N.last x) p
      in x , Shift.member x (Swap.member N.move x q)

generator : fst M
generator = fst chosen

member : P.Member generator
member = snd chosen
