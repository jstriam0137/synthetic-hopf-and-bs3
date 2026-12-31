{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyEtaReference where

-- For the right null components of ⟨ν₆,η₉,E⁷x⟩ a second
-- detector is postcomposition by η²₈ after one suspension.
-- Its reference point comes from η²₈η₁₀ = 12ν₈.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module SixfoldTrack where
  -- A nullhomotopy of 2g on S³ gives a specified null component
  -- of 12v·E⁸g. Its ambiguity is killed by the factor six on v.

  private module DeterminateSphereTrack where
    -- For paths of maps from a positive sphere, a vanishing adjacent
    -- group makes the class of any path between given maps unique.
    open import Cubical.Homotopy.Group.Base using (π'; ∙Π; -Π; ∙Π-lCancel; ∙Π-rCancel; ∙Π-assoc; ∙Π-lUnit)
    open ST using (∣_∣₂; ∥_∥₂)
    import WhiskeredTrack as W
    import ConnectedTodaChoices as C

    module At (n : ℕ) {Y : Pointed₀} (vanish : isContr (π' (suc (suc n)) Y)) where
      private
        M = S₊∙ (suc n) →∙ Y
        e : M
        e = const∙ _ _
        abstract
          trivial : W.Kills (λ (z : M) → z) e
          trivial p = Iso.inv ST.PathIdTrunc₀Iso (C.same e vanish p refl)
          kills : (x : M) → W.Kills (λ (z : M) → z) x
          kills x = W.via {F = λ (z : M) → z} x (∙Π (-Π x)) (∙Π x)
            (λ y → ∙Π-assoc x (-Π x) y ∙ cong (λ z → ∙Π z y) (∙Π-rCancel x) ∙ ∙Π-lUnit y)
            (subst (W.Kills (λ (z : M) → z)) (sym (∙Π-lCancel x)) trivial)
      abstract
        choose : (a b : M) → ∣ a ∣₂ ≡ ∣ b ∣₂ → ∥ a ≡ b ∥₂
        choose a b p = T.rec→Set ST.squash₂ ∣_∣₂
          (W.compare {F = λ (z : M) → z} (kills a)) (Iso.fun ST.PathIdTrunc₀Iso p)

  open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
  open import Cubical.Data.Sigma using (≃-×; _×_)
  open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import ThreeByThree using (send; Period)
  open import SuspendedCofiber using (module Adjunction)
  open Adjunction using (up∙; up∙-composition; up)
  open import SuspendedEtaChain using (η₃)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import JoinInterchange using (normalize-many)
  open ST using (∣_∣₂)
  open IsGroupHom

  open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)

  open import Cubical.Data.Nat.Base using (zero; _+_)
  open import Cubical.HITs.Susp using (suspFun∙; suspFunConst)
  open import NullComponents using (Null)
  open import HigherStems.ScalarComposition using (source-degree; degree)
  open import SuspensionComposition using (S; module Along)
  open ST using (∥_∥₂)
  import IndexedSuspensions as I
  import StemSeven.EtaPre as Pre
  import SuspendedTrackKernel as Kernel
  module Def = DeterminateSphereTrack
  import StableTrackComparison as Tracks
  import TrackReadout

  private
    d = degree 2 2
    A = π'Gr 18 (S 2)
    B = π'Gr 10 (S 7)

    abstract
      pinch : (k : ℕ) → Along.ordinary 2 2 k d ≡ degree (k + 2) 2
      pinch zero = refl
      pinch (suc k) = cong (λ z → suspFun∙ (fst z)) (pinch k) ∙ Kernel.Pinch.At.ordinary (k + 2) 2

      unit : (k : ℕ) → Along.ordinary 17 2 k (const∙ (S 17) (S 2)) ≡ const∙ _ _
      unit zero = refl
      unit (suc k) = cong (λ z → suspFun∙ (fst z)) (unit k) ∙ λ i → suspFunConst (pt (S (k + 2))) i , refl

  module At (v : S 10 →∙ S 7) (six : (x : fst A) → Period 6 A x) where
    private
      h = v ∘∙ degree 10 6
      module R = Tracks.On 17 2 4 h
      abstract
        vanishes : (x : fst A) → isInKer R.post (fst (iterate 18 2 8) x)
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          let u = raise 18 2 7 g
              by = Pre.With.At.by u (S 7)
              f = π'∘∙Hom 26 v
          in cong (fst by) (source-degree 10 6 v)
            ∙ homPresℤ· by ∣ v ∣₂ (pos 6)
            ∙ send {n = 6} f _ (send {n = 6} (iterate 18 2 8) ∣ g ∣₂ (six ∣ g ∣₂))

        test : R.Condition
        test x = cong (fst R.post) (I.Classes.unpack 26 10 _ _ (TrackReadout.At.read 17 2 8 x))
          ∙ vanishes x

        mark : ∣ h ∘∙ up∙ 8 d ∣₂ ≡ pos 12 ℤ[ B ]· ∣ v ∣₂
        mark = cong (fst (π'∘∙Hom 10 h)) (cong ∣_∣₂ (pinch 8))
          ∙ source-degree 10 2 h ∙ cong (pos 2 ℤ[ B ]·_) (source-degree 10 6 v)
          ∙ sym (multiply B ∣ v ∣₂ 2 6)

        null : (g : S 17 →∙ S 2) → ∣ d ∘∙ g ∣₂ ≡ 1π' 18 → ∥ Null (R.act (d ∘∙ g)) ∥₂
        null g p = ST.map (_∙ (cong (h ∘∙_) (unit 8) ∙ snd (post∘∙ (S 25) h)))
          (T.rec→Set ST.squash₂ (λ z → ∣ cong R.act z ∣₂) (R.Given.same test)
            (Iso.fun ST.PathIdTrunc₀Iso p))

    abstract
      chosen : (g : S 17 →∙ S 2) → ∣ d ∘∙ g ∣₂ ≡ 1π' 18 →
        (u : S 10 →∙ S 7) → ∣ u ∣₂ ≡ pos 12 ℤ[ B ]· ∣ v ∣₂ →
        isContr (π' 12 (S 7)) → ∥ Null (u ∘∙ up∙ 8 g) ∥₂
      chosen g p u m zero₄ = ST.rec ST.squash₂ (λ t → ST.map
        ((cong (_∘∙ up∙ 8 g) t ∙ ∘∙-assoc h (up∙ 8 d) (up∙ 8 g)
          ∙ cong (h ∘∙_) (sym (up∙-composition 8 d g))) ∙_) (null g p))
        (Def.At.choose 10 zero₄ u (h ∘∙ up∙ 8 d) (m ∙ sym mark))

open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
open import Cubical.Data.Sigma using (≃-×; _×_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SuspendedCofiber using (module Adjunction)
open Adjunction using (up∙; up∙-composition; up)
open import SuspendedEtaChain using (η₃)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; raise; module Post)
open import JoinInterchange using (normalize-many)
open ST using (∣_∣₂)
open IsGroupHom

open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)

open import LowProducts using (ν; η; η²; η²·η)
open import NullComponents using (Null)
open import SuspendedClasses using (normalize)
open import StableStems.Vanishing using (fourth-stem)
open import FifteenFifthInclusion using (x)
open import HigherStems.ScalarComposition using (degree)
import FifteenThirdBinary as Previous
import MooreJamesThird as Moore
import TodaSelection
import EvenTrackObservation as Observation
import SixteenEntrance as Six

open ST using (∥_∥₂)

module At (g : S₊∙ 18 →∙ S₊∙ 3) (e : ∣ g ∣₂ ≡ x) where
  private module A = Observation.At (η 6) (raise 17 2 7 g)
  u = A.F 1 ∘∙ A.R 1
  v = η² 4 ∘∙ u
  private
    module M = Moore.Suspension 17
    module P = SixfoldTrack.At (ν 3) Six.Three.exponent
    abstract
      dies : ∣ degree 2 2 ∘∙ g ∣₂ ≡ 1π' 18
      dies = M.injective _ (sym (TodaSelection.Degree.Action.post 17 2 2 g)
        ∙ send {n = 2} M.E ∣ g ∣₂ (cong (pos 2 ℤ[ π'Gr 17 (S₊∙ 3) ]·_) e
          ∙ snd (fst (fst Previous.chart) fone)))

      align : v ≡ (η² 4 ∘∙ η 7) ∘∙ up∙ 8 g
      align = sym (∘∙-assoc (η² 4) (A.F 1) (A.R 1))
        ∙ cong₂ _∘∙_ (cong (η² 4 ∘∙_) (normalize 9 (η 6)))
          (normalize 24 (raise 17 2 7 g) ∙ sym (normalize-many 17 2 8 g))

  abstract
    reference : ∥ Null v ∥₂
    reference = ST.map (align ∙_) (P.chosen g dies (η² 4 ∘∙ η 7) (η²·η 3) (fourth-stem 2))
