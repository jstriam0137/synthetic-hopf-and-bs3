{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenRimParity where

-- H₁₄ cannot vanish on W₁₇ν. Otherwise it would factor through
-- the stable group, where both binary axes come from S¹³ and
-- the remaining summand is uniquely divisible by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import MarkedSixth using (sixth-stem)
open import WhiteheadReadout using (module TwoCases)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (module StableRight; ν)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import HigherBinary using (module Stem19)
open import NineteenMiddleColumns
open import NineteenRimHopf using (parity; from-thirteen; earlier; onto)
open import NineteenUpperCoordinates using (up₁₈)
open import NineteenSection using (Model; sphere; a; b; first; second)
import NineteenThirteenLifts as Lift
import ParityByLifts
import InvolutionQuotient
import IndexedSuspensions as I
import SquareOrder
open IsGroupHom

module Bit = TwoCases (sixth-stem 17)
module Cyclic = Chart 23 (Stem.G 3 28) (third-stem 28)
p = Seventeen.Current.attaching
wν = fst p Cyclic.generator
top = compGroupEquiv up₁₈ (Stem.stabilize 19 25)
stable = compGroupHom E₁₇ (GroupEquiv→GroupHom top)

private
  module L = GroupStr (snd Stem19.L)
  right = GroupEquiv→GroupHom top
  by = StableRight.precompose 3 28 (ν 28) (S₊∙ 17)

  abstract
    halves : (x : fst Stem19.L) → fst (fst Stem19.twice) x ≡ x L.· x
    halves x = Σ≡Prop (λ _ → T.squash₁) refl

    two : (x : fst Thirteen.Z) → GroupStr._·_ (snd Thirteen.Z) x x ≡ 1π' 31
    two x = cong (GroupStr._·_ (snd Thirteen.Z) x) (sym (GroupStr.·IdR (snd Thirteen.Z) x))
      ∙ Chart.period 1 _ (sixth-stem 17) x

    cover : isSurjective stable
    cover = compSurjective E₁₇ right seventeen (λ y → T.∣ invEq (fst top) y , secEq (fst top) y ∣₁)

    killed : isInKer stable wν
    killed = cong (fst right) (Seventeen.Current.killed Cyclic.generator) ∙ pres1 (snd right)

    period : Period 2 A₁₇ wν
    period = cong (pos 2 ℤ[ A₁₇ ]·_) (cong (fst p) (third-stem-at-one 28))
      ∙ send {n = 2} by _ (SquareOrder.OddSquare.On.twice 14 128 refl)

    kernel : (x : fst A₁₇) → isInKer stable x →
      T.∥ Σ[ k ∈ Cubical.Data.Int.Base.ℤ ] k ℤ[ A₁₇ ]· wν ≡ x ∥₁
    kernel x t = T.map (λ { (v , q) → let k = pos (fst (invEq (fst (third-stem 28)) v))
      in k , sym (homPresℤ· p Cyclic.generator k) ∙ cong (fst p) (Cyclic.generates v) ∙ q })
      (Seventeen.Current.preimage (13 , refl) (12 , refl) x
        (sym (retEq (fst top) (fst E₁₇ x))
          ∙ cong (invEq (fst top)) (t ∙ sym (pres1 (snd top))) ∙ retEq (fst top) _))

  abstract
    reads : (x : fst A₁₃) → fst stable (fst from-thirteen x) ≡ fst Lift.up x
    reads x = I.Classes.unpack 64 45 _ _ (I.through 19 0 25 (fst (iterate 31 12 8) x))

  module Check = ParityByLifts.At 6 0 stable parity cover onto (sphere 25) Stem19.twice halves two
    using (module Under)

  module If (z : isInKer parity wν) where
    abstract
      trivial : (x : fst A₁₇) → isInKer stable x → isInKer parity x
      trivial x t = T.rec (ST.squash₂ _ _) (λ { (k , q) →
        cong (fst parity) (sym q) ∙ homPresℤ· parity wν k ∙ cong (k ℤ[ Thirteen.Z ]·_) z
        ∙ rUnitℤ· Thirteen.Z k }) (kernel x t)

    module C = Check.Under trivial using (module Dsc; f; impossible)

    abstract
      early : (u : fst Model) → isInIm Lift.up (fst (fst (sphere 25)) u) → isInKer C.f u
      early u = T.rec (ST.squash₂ _ _) (λ { (x , q) → cong (fst C.Dsc.hom) (sym q ∙ sym (reads x))
        ∙ C.Dsc.triangle (fst from-thirteen x) ∙ earlier x })

      impossible : Empty.⊥
      impossible = C.impossible Bit.one Bit.live
        (early a (subst (isInIm Lift.up) (sym first) Lift.long))
        (early b (subst (isInIm Lift.up) (sym second) Lift.short))

abstract
  detects : fst parity wν ≡ Bit.one
  detects = Sum.rec (λ z → Empty.rec (If.impossible z)) (λ q → q)
    (Bit.cases (fst parity wν))

module Split = InvolutionQuotient.At stable parity cover wν Bit.one Bit.cases
  Bit.live detects killed period kernel
