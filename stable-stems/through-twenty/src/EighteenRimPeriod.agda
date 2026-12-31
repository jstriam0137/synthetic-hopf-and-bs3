{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenRimPeriod where

-- Lift W₁₉ three times, adjusting by W₁₆ν to put the Hopf value
-- at ν. The fourth multiple suspends to W₁₇η², so the twelfth
-- multiple compares with the involution furnished by the η-cube.

open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T

private module EighteenRimCube where
  -- Multiply a lift of W₁₇η by η. This gives an involution above
  -- W₁₇η² with H₁₆ equal to η³, the midpoint of the third stem.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Range using (module Stem)
  open import StableStems.Third using (third-stem-at-one)
  open import StableSecond using (second-stem; second-stem-at-one)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import LowProducts using (η; η²; η·η; η²·η; module ηη; module η²η)
  open import IndexedSuspension using (same)
  open import MuProduct using (module Right)
  open import ThreeByThree using (Period)
  open import EighteenUpperColumns using (A₁₆; E₁₆; module Seventeen)
  open import EighteenRimDouble using (H₁₆; module J; module C)
  open import EighteenMooreBoundary using (module Q₁₇)
  import SeventeenRimReadings as Old
  import SeventeenRimColumns as Rim
  import EtaSuspensionMarks as M
  import JamesInvariant
  open ST using (∣_∣₂)

  private
    module N = JamesInvariant.With 13 29 (11 , refl) (10 , refl) (η 27) (10 , refl) (9 , refl)
      using (natural)
    module A = Right (S₊∙ 16) 30
    module B = Right (S₊∙ 17) 31
    module D = Right (S₊∙ 29) 28 using (by-η)
    abstract
      cube : fst D.by-η Old.B.one ≡ pos 12 ℤ[ J.Z ]· C.generator
      cube = cong (fst D.by-η) (second-stem-at-one 25)
        ∙ sym three ∙ η²·η 24 ∙ cong (pos 12 ℤ[ J.Z ]·_) (sym (third-stem-at-one 24))
        where
        three : η²η.at 24 ≡ ∣ η² 25 ∘∙ η 28 ∣₂
        three = cong ∣_∣₂ (cong₂ _∘∙_ (same 30 28 (η²η.left 24) (η² 25) (M.left² 24))
          (same 31 30 (η²η.right 24) (η 28) (M.right² 24)))

      commute : (x : fst Rim.A₁₆) →
        fst E₁₆ (fst A.by-η x) ≡ fst B.by-η (fst Rim.E₁₆ x)
      commute = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 32 33 g (η 30))

      square : fst (fst (second-stem 29)) (1 , tt) ≡ ∣ η 30 ∘∙ η 31 ∣₂
      square = second-stem-at-one 29
        ∙ cong ∣_∣₂ (same 34 32 (η² 29) (Stem.suspend 2 (η² 0) 29) (M.square 29))
        ∙ sym (η·η 29)
        ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 33 32 (ηη.left 29) (η 30) (M.left 29))
          (same 34 33 (ηη.right 29) (η 31) (M.right 29)))

      mark : fst B.by-η Rim.wη ≡ Q₁₇.w
      mark = cong ∣_∣₂ (∘∙-assoc Seventeen.J.W.w (η 30) (η 31))
        ∙ cong (fst Seventeen.Current.attaching) (sym square)

  abstract
    lift : T.∥ Σ[ v ∈ fst A₁₆ ] (fst E₁₆ v ≡ Q₁₇.w) ×
      (fst H₁₆ v ≡ pos 12 ℤ[ J.Z ]· C.generator) × Period 2 A₁₆ v ∥₁
    lift = T.map (λ { (v , t , p) → fst A.by-η v ,
      commute v ∙ cong (fst B.by-η) t ∙ mark ,
      N.natural v ∙ cong (fst D.by-η) p ∙ cube , A.twice v }) Old.lift-high

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import StableStems.Third using (third-stem; third-stem-at-one)
open import EighteenUpperColumns
open import EighteenRimDouble using (H₁₆; module J; module C; twice; wν)
open import EighteenMooreBoundary using (module Q₁₇)
open import EighteenWhiteheadLift using (fourth)
import EighteenUpperParity as Parity

import CyclicHopfPeriod

P = Sixteen.Current.attaching
module Test = CyclicHopfPeriod.At 23 (third-stem 26) (third-stem 24)
  (π'-comm 32 {A = S₊∙ 16}) (π'-comm 30 {A = S₊∙ 29})
  P E₁₆ H₁₆ (Sixteen.Current.preimage (12 , refl) (11 , refl))
private
  module Change = CyclicHopfPeriod.Correct E₁₆ H₁₆ Parity.P.t Parity.R.correct using (change)

  abstract
    double : T.∥ Σ[ k ∈ ℤ ] k ℤ[ J.Z ]· fst H₁₆ (fst P Test.A.generator)
        ≡ pos 2 ℤ[ J.Z ]· C.generator ∥₁
    double = T.map (λ { (k , p) → k , cong (k ℤ[ J.Z ]·_)
      (cong (fst H₁₆) (cong (fst P) (third-stem-at-one 26))) ∙ p }) twice

    triple : pos 3 ℤ[ A₁₇ ]· Q₁₇.w ≡ Q₁₇.w
    triple = cong (GroupStr._·_ (snd A₁₇) Q₁₇.w) Q₁₇.period
      ∙ GroupStr.·IdR (snd A₁₇) _

  module Bound = Test.Given double using (joint; period)

open Bound public using (joint)
Marked : fst A₁₆ → Type₀
Marked x = (fst rise x ≡ w) × (fst H₁₆ x ≡ C.generator)

abstract
  exists : T.∥ Σ[ x ∈ fst A₁₆ ] Marked x ∥₁
  exists = T.rec T.squash₁ (λ { (v , t) → T.map
    (λ { (x , q , p) → x , cong (fst from-seventeen) q ∙ t , p })
    (Change.change v C.generator (cong fst (Parity.reads v t))) }) (onto w)

  period : (x : fst A₁₆) → Marked x → Period 24 A₁₆ x
  period x (p , q) = T.rec (ST.squash₂ _ _) (λ { (v , r , h , t) →
    Bound.period 12 refl x v q (multiply A₁₇ (fst E₁₆ x) 3 4
      ∙ cong (pos 3 ℤ[ A₁₇ ]·_) (fourth (fst E₁₆ x) p)
      ∙ triple ∙ sym r) h t }) EighteenRimCube.lift

  midpoint : Period 12 J.Z (fst H₁₆ (fst P Test.A.generator))
  midpoint = cong fst (Parity.Parity.killed _
    (cong (fst from-seventeen) (Sixteen.Current.killed Test.A.generator)
      ∙ pres1 (snd from-seventeen)))
