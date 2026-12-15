{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EleventhEtaFactor where

-- Four times every member of <sigma_2,16,nu_2> is an eta-square
-- product of a member of the companion bracket <sigma_2,16,eta>.
-- The companion is not identified here with <eta,2,8 sigma_2>.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
import HigherStems.EtaCube as Cube
import HigherStems.Eleventh as Eleven
import HigherStems.FourthVanishing as Fourth
import HigherStems.NullhomotopyUniqueness as Nulls
import HigherStems.TodaFactorization as Factorization

eta-right : S₊∙ 21 →∙ S₊∙ 20
eta-right = Cube.eta 15

eta-tail : S₊∙ 23 →∙ S₊∙ 21
eta-tail = Cube.eta 16 ∘∙ Cube.eta 17

eta-square : S₊∙ 24 →∙ S₊∙ 22
eta-square = Cube.eta 17 ∘∙ Cube.eta 18

private
  last : S₊∙ 23 →∙ S₊∙ 23
  last = degree 22 4
  module F = Factorization.For Eleven.left Eleven.middle Eleven.right last eta-right eta-tail
  module V = Nulls.FromVanishing (S₊∙ 23) (S₊∙ 20) Fourth.class-zero

module Companion = F.Companion

-- These are ninth-stem representatives at the stable sphere S^13.
companion-representative : Companion.LeftNull → Companion.RightNull → Stem.Representative 9 2
companion-representative = Companion.representative

product-representative : Stem.Representative 9 2 → Stem.Representative 11 0
product-representative f = f ∘∙ eta-square

product : Companion.Candidate → fst (Stem.G 11 0)
product c = ST.map product-representative (fst c)

abstract
  companion-right-zero : ST.∣ Eleven.middle ∘∙ eta-right ∣₂
    ≡ ST.∣ const∙ (S₊∙ 21) (S₊∙ 20) ∣₂
  companion-right-zero = target-degree (Cube.eta 14) 16
    ∙ multiply (π'Gr 20 (S₊∙ 20)) ST.∣ eta-right ∣₂ 8 2
    ∙ cong (pos 8 ℤ[ π'Gr 20 (S₊∙ 20) ]·_) (Cube.two-eta 15)
    ∙ rUnitℤ· (π'Gr 20 (S₊∙ 20)) (pos 8)

private
  companion-null : PT.∥ Companion.RightNull ∥₁
  companion-null = Iso.fun ST.PathIdTrunc₀Iso companion-right-zero

  abstract
    factor-class : ST.∣ Eleven.right ∘∙ last ∣₂ ≡ ST.∣ eta-right ∘∙ eta-tail ∣₂
    factor-class = source-degree 22 4 Eleven.right ∙ sym Cube.at-fifteen-suspended

    four-class : (x : Eleven.Bracket.Classes) →
      F.Along.class-map x ≡ pos 4 ℤ[ Stem.G 11 0 ]· x
    four-class = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree 22 4)

    suspended-tail : suspFun∙ (fst eta-tail) ≡ eta-square
    suspended-tail = Pre.With.to-normal eta-tail
      ∙ suspend-composite-at 21 22 (Cube.eta 16) (Cube.eta 17)

    product-class : (x : Companion.Classes) →
      F.Through.class-map x ≡ ST.map product-representative x
    product-class = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (cong (f ∘∙_) suspended-tail))

abstract
  -- Mere existence is retained: this does not select compatible defining
  -- nullhomotopies, identify a canonical mu, or assert nonvanishing.
  four-factors : (c : Eleven.Candidate) →
    PT.∥ Σ[ d ∈ Companion.Candidate ]
      pos 4 ℤ[ Stem.G 11 0 ]· fst c ≡ product d ∥₁
  four-factors c = PT.map
    (λ { (d , path) → d , sym (four-class (fst c)) ∙ path ∙ product-class (fst d) })
    (F.candidate V.equal factor-class companion-null c)
