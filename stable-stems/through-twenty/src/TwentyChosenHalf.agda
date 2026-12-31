{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyChosenHalf where

-- A specified half of κν² on the first stable sphere. The two
-- representatives used below are class variables, so both descend
-- through set truncation without any choice principle.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST

private module TwentyHighChoice where
  -- The image of the right-hand null component and the unique
  -- left-hand null component select an actual bracket value on S²².

  open import Cubical.Foundations.Pointed
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)

  private module EtaKappaTrack where
    -- Compare η₃Ex to ε₃ν̄₁₁ on S³. Postcomposition by ν on S²⁵
    -- removes the ambiguity of this comparison. The resulting track
    -- is a reference in the actual image of the right null components.
    open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (≃-×; _×_)
    open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import ThreeByThree using (send; Period)
    open import SuspendedCofiber using (module Adjunction)
    open Adjunction using (up∙; up∙-composition; up)
    open import LowProducts using (ν; η)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import JoinInterchange using (normalize-many)
    open ST using (∣_∣₂)
    open IsGroupHom
    open ST using (∥_∥₂)
    open import Cubical.Foundations.HLevels using (isSetΠ)
    open import NullComponents using (Null)
    open import StableStems.Vanishing using (fifth-stem)
    open import HigherStems.TodaCofiber using (module For)
    import EpsilonEightImage as Eight
    import EpsilonEightStable
    import AttainedNull
    import EvenTrackObservation as Observation
    import StableTrackComparison as Tracks
    import TrackReadout
    import IndexedSuspensions as I
    import ConnectedTodaChoices

    module P = AttainedNull.At {S₊∙ 41} (ν 17)
    module J = For (ν 6) (η 11) (ν 10)
    module R = Tracks.On 18 2 11 (ν 17)
    module Q = ConnectedTodaChoices.At (ν 6) (η 11) (ν 10) (fifth-stem 4) (fifth-stem 7)

    Vanish = (z : π' 20 (S₊∙ 3)) → isInKer R.post (fst (iterate 19 2 22) z)

    module Given (kill : Vanish) where
      private
        abstract
          test : R.Condition
          test z = cong (fst R.post) (I.Classes.unpack 41 24 _ _ (TrackReadout.At.read 18 2 22 z))
            ∙ kill z
        module A = P.Pull (up∙ 22) (R.Given.same test)

      module ForMap (g : S₊∙ 18 →∙ S₊∙ 3) where
        u = η 0 ∘∙ suspMap 17 g
        module Obs = Observation.At (η 6) (raise 17 2 7 g)
        high = Obs.F 16 ∘∙ Obs.R 16
        private
          abstract
            shift : up∙ 22 u ≡ high
            shift = up∙-composition 22 (η 0) (suspMap 17 g)
              ∙ cong₂ _∘∙_ (normalize-many 3 2 22 (η 0) ∙
                  I.Maps.unpack 25 24 _ _ (I.combine 3 2 6 16 (η 0))
                    ∙ sym (normalize-many 9 8 16 (η 6)))
                (normalize-many 18 3 22 (suspMap 17 g)
                  ∙ sym (I.Maps.unpack 40 25 _ _ (I.combine 17 2 1 22 g))
                  ∙ I.Maps.unpack 40 25 _ _ (I.combine 17 2 7 16 g)
                  ∙ sym (normalize-many 24 9 16 (raise 17 2 7 g)))

        abstract
          choose : (e : S₊∙ 11 →∙ S₊∙ 3) → ∣ u ∣₂ ≡ fst (π'∘∙Hom 18 e) Eight.bar →
            P.Origin high
          choose e s = subst P.Origin shift (Q.use (P.set _) Eight.bracket via)
            where
            via : (c : Eight.B.Choices) → Eight.B.value c ≡ Eight.bar → P.Origin (up∙ 22 u)
            via (p , q) t = A.transport-null u (e ∘∙ (J.extension p ∘∙ J.coextension q))
              (s ∙ cong (fst (π'∘∙Hom 18 e))
                (sym (cong ∣_∣₂ (J.factorization p q) ∙ t)))
              (EpsilonEightStable.For.chosen e (J.extension p) (J.extension-restrict p) (J.coextension q))

  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
  import Cubical.Data.Empty as Empty
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import LowProducts using (ν; η)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import Cubical.Foundations.HLevels using (isSetΠ)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  open import JoinInterchange using (normalize-many)
  open EtaKappaTrack using (Vanish; module P)
  import EpsilonEightImage as Eight
  import IndexedSuspensions as I
  open import SuspensionOffsets using (later)
  import ProjectedTodaValue as Project
  import TwentyHighRise as Rise

  open ST using (∣_∣₂; ∥_∥₂)

  module At (kill : Vanish) (g : S₊∙ 18 →∙ S₊∙ 3) where
    module A = EtaKappaTrack.Given.ForMap kill g
    open Rise.At g using (h; module B)
    private
      module V = Project.At (ν 17) (η 22) h

      abstract
        left : ∥ B.LeftNull ∥₂
        left = Project.determined (ν 17 ∘∙ η 22) (fifth-stem 15)
          (isContr→isProp (fourth-stem 16) _ _)

        adjust : A.high ≡ η 22 ∘∙ h
        adjust = cong₂ _∘∙_ (normalize-many 9 8 16 (η 6)
          ∙ sym (I.Maps.unpack 25 24 (η 22) _ (later 1 6 16 (η 0))))
          (normalize-many 24 9 16 (raise 17 2 7 g)
            ∙ sym (I.Maps.unpack 40 25 _ _ (I.combine 17 2 7 16 g)))

    abstract
      choose : (a : π' 11 (S₊∙ 3)) →
        ((e : S₊∙ 11 →∙ S₊∙ 3) → ∣ e ∣₂ ≡ a → ∣ A.u ∣₂ ≡ fst (π'∘∙Hom 18 e) Eight.bar) → B.Candidate
      choose a p = ST.elim {B = λ v → v ≡ a → B.Candidate}
        (λ _ → isSetΠ λ _ → V.set)
        (λ e r → V.choose left (subst P.Origin adjust (A.choose e (p e r)))) a refl

open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.HLevels using (isSetΠ; isSetΣSndProp)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import StableStems.Range using (module Stem)
open import KappaNuSquare using (X; κν²)
open import DyadicPowers using (module Op)
open import TwentySixthEntry using (x; on-representative)

import TwentyHighRise
import ThirdSeventeenAnnihilation as Control
import EtaKappaCompare
import LowClassification as Low
import TwentyHalfReverse
import IndexedSuspensions as I
open ST using (∣_∣₂)

private
  up = fst (fst (Stem.stabilize 20 24))
  Half = Σ[ v ∈ fst (Stem.G 20 0) ] Op.twice X (up v) ≡ κν²

  module At (g : S₊∙ 18 →∙ S₊∙ 3) (r : ∣ g ∣₂ ≡ x) where
    module A = TwentyHighChoice.At Control.vanish g
    module B = TwentyHighRise.At g
    abstract
      candidate : B.B.Candidate
      candidate = A.choose Low.generator λ e p →
        cong (fst (π'∘∙Hom 18 (η 0))) (cong (fst (iterate 17 2 1)) r)
        ∙ EtaKappaCompare.At.product e p

      selected : Half
      selected = let v = fst candidate in v ,
        (cong (Op.twice X) (I.Classes.unpack 65 45 _ _ (I.through 20 0 24 v))
          ∙ TwentyHalfReverse.At.double g (on-representative g r) _
            (B.member v (snd candidate)))

  abstract
    chosen : Half
    chosen = ST.elim {B = λ z → z ≡ x → Half}
      (λ _ → isSetΠ λ _ → isSetΣSndProp ST.squash₂ (λ _ → ST.squash₂ _ _))
      At.selected x refl

on-twenty-two : fst (Stem.G 20 0)
on-twenty-two = fst chosen

half : fst X
half = up on-twenty-two

double : Op.twice X half ≡ κν²
double = snd chosen
