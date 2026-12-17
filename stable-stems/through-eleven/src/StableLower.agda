{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableLower where

private
  module LowerImages where
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (module Torsion)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemThree.FiniteFamilyBound using (ImageBound)
    open import TenthImage using (from-four; times-four; times-three; times-five; twenty-four)
    open import TenthSuspensions using (A; E₉; from-nine)
    open import OctonionicSquare using (module Tenth)
    open import StemSeven.FourthStem using (q)
    open import StemSeven.Cyclic120 using (module Chart)
    open import UnstableClient as U using (fourteen-seven)
    import ThreeImage as Low
    import FiveImage as High
    import QuaternionicImage as Q
    import NullHopf as Hopf
    import MarkedNullHopf as Mark
    import LowerPeriod as L
    import JamesBoundary
    import JamesBottom

    open IsGroupHom
    private
      module M = GroupStr (snd (A 9))
      module Top = Chart 119 Q.B fourteen-seven
      four = compGroupHom from-four (Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 4)

    Separate = L.Separated L.stable

    -- The test at the stable end is equivalent to an exponent on S⁹.
    -- In particular, it can also be supplied at any earlier stage.
    abstract
      from-period : ((x : fst (A 3)) → times-three 4 x ≡ 1π' 19) → Separate
      from-period p = L.from-exponent L.stable 1 λ x →
        sym (homPresℤ· from-nine (fst L.double-three x) (pos 2))
        ∙ cong (fst from-nine) (sym (multiply (A 9) (fst L.from-three x) 2 2) ∙ p x)
        ∙ pres1 (snd from-nine)

      top-zero : (odd : ImageBound 3 (times-five 8)) → isInKer (Low.AtTen.four odd) Low.qσ′
      top-zero odd = homPresℤ· E₉ (fst from-four Low.qσ′) (pos 9)
        ∙ multiply (A 10) (fst E₉ (fst from-four Low.qσ′)) 3 3
        ∙ cong (pos 3 ℤ[ A 10 ]·_) (Hopf.ReverseProduct.quaternionic 3 Mark.opposite-at-two q Top.generator)
        ∙ rUnitℤ· (A 10) (pos 3)

    module With (separate : Separate) where
      module Period = L.With separate

      abstract
        fourth : (x : fst (A 4)) → times-four 4 x ≡ 1π' 19
        fourth x = cong (fst four) (sym (secEq chart x) ∙ U.Q.formula 12 (fst v) (snd v))
          ∙ pres· (snd four) _ _
          ∙ cong₂ M._·_ axis (Period.four-three (snd v)) ∙ M.·IdL _
          where
          chart : (fst Q.B × fst (A 3)) ≃ fst (A 4)
          chart = fst (U.quaternionic 12)
          v : fst Q.B × fst (A 3)
          v = invEq chart x
          axis : isInKer four (fst (U.Q.post 12) (fst v))
          axis = multiply (A 9) (fst from-four (fst (U.Q.post 12) (fst v))) 2 2
            ∙ cong (pos 2 ℤ[ A 9 ]·_) (Period.quaternionic Mark.opposite-at-two (fst v))
            ∙ rUnitℤ· (A 9) (pos 2)

        bottom : High.Bottom
        bottom = JamesBottom.from-four fourth

        odd : ImageBound 3 (times-five 8)
        odd = JamesBoundary.estimate bottom

      module Image = Low.Reduction odd (top-zero odd)

      abstract
        eight : ImageBound 8 (times-four 9)
        eight = Image.eight

        even : (c : Low.JamesLift.Choice) → L.Epsilon c → ImageBound 4 (times-four 9)
        even = Image.four

        together : (c : Low.JamesLift.Choice) → L.Epsilon c → ImageBound 24 (fst Tenth.double)
        together c e = twenty-four (even c e) odd

-- The adjoint of any S¹³ → S³ lifts to the eleven-dimensional
-- presentation of the circle bundle. Read ten suspensions of
-- that lift and use the cell filtration to obtain a 2-power bound.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp^'; north; south; merid; suspFun)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.NineRunExcision using (up; compose)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineJamesRange using (pow2)
open import SuspensionComposition using (iterate; module Along)
open import TenthSuspensions using (A; from-nine)
open import StemSeven.CircleExponents using (Exponent)
import WordTwelve
import FilteredReadout
import EnhancedDegrees as G
import LowerPeriod as L

private
  adj = botᵣIso {A = S₊∙ 2} 12
  eval : Susp (typ (Ω (S₊∙ 3))) → S₊ 3
  eval north = north
  eval south = north
  eval (merid p i) = p i

  module At (e : Enhanced) where
    module F = FilteredReadout.On e (G.first 9) (G.second 8)
      (G.sixth 8) (G.fifth 10) (G.fourth 12) (G.first 18) (G.five-pair e)
    X = P.cofib (Enhanced.a₁₀ e)
    f : X → typ (Ω (S₊∙ 3))
    f = fst ∘ Enhanced.read e
    project : Susp X → S₊ 3
    project = eval ∘ suspFun f

    abstract
      read : (u : S₊∙ 12 →∙ Ω (S₊∙ 3)) (z : S₊ 12 → X) → f ∘ z ≡ fst u →
        fst (Iso.fun adj u) ≡ project ∘ suspFun z
      read u z p = funExt λ { north → refl ; south → refl ; (merid x i) →
        cong (λ h → h x i) (sym p) }

      bound : (u : S₊∙ 12 →∙ Ω (S₊∙ 3)) →
        pos (pow2 7) ℤ[ A 12 ]· fst (iterate 12 2 9) ∣ Iso.fun adj u ∣₂ ≡ 1π' 22
      bound u = cong (pos (pow2 7) ℤ[ A 12 ]·_) (Along.computes 12 2 9 (Iso.fun adj u))
        ∙ T.rec (ST.squash₂ _ _) (λ { (z , p) →
          F.readout (up 9 project) (up 10 z) (Along.ordinary 12 2 9 (Iso.fun adj u))
            (cong (up 9) (read u z p) ∙ compose 9 project (suspFun z)) })
          (WordTwelve.covers e (fst u))

  total = iterate 12 2 9
  abstract
    base : (u : S₊∙ 13 →∙ S₊∙ 3) → pos (pow2 7) ℤ[ A 12 ]· fst total ∣ u ∣₂ ≡ 1π' 22
    base u = T.rec (ST.squash₂ _ _) (λ { (e , _) →
      cong (λ v → pos (pow2 7) ℤ[ A 12 ]· fst total ∣ v ∣₂) (sym (Iso.sec adj u))
      ∙ At.bound e (Iso.inv adj u) }) WordTwelve.stages

abstract
  power : (x : fst (A 3)) → pos (pow2 7) ℤ[ A 12 ]· fst total x ≡ 1π' 22
  power = ST.elim (λ _ → ST.isSetPathImplicit) base

  separate : LowerImages.Separate
  separate = L.from-exponent L.stable 6 λ x →
    cong (pos (pow2 6) ℤ[ A 12 ]·_) (homPresℤ· from-nine (fst L.from-three x) (pos 2))
    ∙ sym (multiply (A 12) (fst total x) (pow2 6) 2) ∙ power x

module Estimates = LowerImages.With separate
