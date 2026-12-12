{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaSquareDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; idIsEquiv; invEq; retEq)
open import Cubical.HITs.Sn.Base using (S₊∙; ptSn)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import HopfLiftDesuspension using (lift-through-Hopf)
open import MetastableEtaClassification using (η₃η₄)
open import StableHopfMultiple using (module Multiple)
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import QuaternionicGeneration as Reduction
import QuaternionicBoundaryStable as Calibration
open import StemThree.JamesExponent using (Exponent; module FromBottom)
import StemThree.HopfTwoPrimary as Two
import StemThree.SphereThomSqFour as Thom

eta-square : π' 5 (S₊∙ 3)
eta-square = ST.∣ η₃η₄ ∣₂

private
  l : isEquiv (Stage.sphere3-multiply (ptSn 3))
  l = subst isEquiv (sym (funExt Stage.sphere3-unit-left)) (idIsEquiv _)
  r : isEquiv (λ a → Stage.sphere3-multiply a (ptSn 3))
  r = subst isEquiv (sym (funExt Stage.sphere3-unit-right)) (idIsEquiv _)
  module Actual = Reduction.Construction (ptSn 3) Stage.sphere3-multiply l r
  module Cal = Calibration.Construction (ptSn 3) Stage.sphere3-multiply l r
  module Q = Actual.Q
  module U = Q.Hopf.Uniform
  module Primary = Two.On Q.projection-pointed (Thom.Family.witness U.family U.northChart U.totalEquiv)
  F = π'Gr 5 Q.LES.fib
  module W = Actual.W
  module Six = Multiple 6
  module Col = Six.ExactColumn F Q.degree-to-hopf Q.connecting7 Q.integer-exact-at-pi7S4
    Q.hopf-class Q.degree-one-is-hopf
  module Bottom = GroupStr (snd (π'Gr 4 (S₊∙ 2)))
  hopf = π'∘∙Hom 4 HopfMap

-- Vanishing of η² would kill π₅(S²). The degree-three correction and
-- double lift in the James filtration would then make six annihilate π₆(S³).
module IfZero (vanishes : eta-square ≡ 1π' 5) where
  private
    contracts : (x : π' 5 (S₊∙ 3)) → x ≡ 1π' 5
    contracts x = PT.rec (ST.squash₂ _ _)
      (λ { (inl p) → p ; (inr p) → p ∙ vanishes }) (five-three-choice x)

    kills-bottom : Exponent 1 (π'Gr 4 (S₊∙ 2))
    kills-bottom = ST.elim (λ x → isProp→isSet (ST.squash₂ _ _)) λ f →
      Bottom.·IdR _ ∙ sym (cong ST.∣_∣₂ (snd (lift-through-Hopf f)))
      ∙ cong (fst hopf) (contracts ST.∣ fst (lift-through-Hopf f) ∣₂)
      ∙ IsGroupHom.pres1 (snd hopf)

    kills-fibre : Exponent 6 F
    kills-fibre b = PT.rec (ST.squash₂ _ _) kill (Q.fibre-groups-merely-spherical 5)
      where
      kill : GroupEquiv F (π'Gr 5 (S₊∙ 3)) → pos 6 ℤ[ F ]· b ≡ 1π' 6
      kill chart = sym (retEq (fst chart) _) ∙ cong (invEq (fst chart))
        (homPresℤ· hom b (pos 6) ∙ FromBottom.six-three-exponent 1 kills-bottom (fst hom b)
          ∙ sym (IsGroupHom.pres1 (snd hom))) ∙ retEq (fst chart) _
        where hom = GroupEquiv→GroupHom chart

  -- The Hopf invariant of the projection is a unit. The Whitehead square
  -- has absolute Hopf invariant two, so this would also kill twelve times x.
  twelve-zero : pos 12 ℤ[ π'Gr 7 (S₊∙ 5) ]· Q.suspended-hopf-class ≡ 1π' 8
  twelve-zero = Col.boundary→stable Cal.projection-unit
    (kills-fibre (fst Q.connecting7 W.square))

eta-square-nonzero : eta-square ≡ 1π' 5 → ⊥
eta-square-nonzero p = Primary.twelve-x-nonzero (IfZero.twelve-zero p)
