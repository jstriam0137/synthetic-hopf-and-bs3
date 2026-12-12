{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicRotation where

-- A version of the test with no subtraction of the two axes inside
-- the four-variable calculation. Only the rotated meridian is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp.Base using (north; south)
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.OctonionicHopf as O
import SyntheticGeometry.BS3.CayleyDickson as CD
open import BS3OctonionicProjection using (projection)
open import BS3OctonionicLaw using (MultiplicationLaw; LawAt; meridian)
import CofiberLoopPower
import JoinRotation
import MixedJoin
import CommutatorDiamond

Q = S₊ 3
u = ptSn 3
open MixedJoin.Loops Q u public using (Space; origin; cycle)

private
  module D = Supplements.Construction Polar.agreement
  module P = CofiberLoopPower.On 14 (S₊∙ 8) projection
  B = D.BS3∙
  e = D.sphere-to-loops
  module Product = O.Construction B e D.multiply (L.unit-left B (S₊∙ 3) e)
    (L.unit-right B (S₊∙ 3) e) (L.preserves B (S₊∙ 3) e)
    (λ x y z → sym (D.Plane.plane-associator x y z))
  chart = fst Product.coordinates

module Double = CD.Double (S₊ 2) Product.Imaginaries.imaginaries
  (λ x y z → sym (D.Plane.plane-associator x y z))
module Normal = CommutatorDiamond.On (S₊ 2) Product.Imaginaries.imaginaries
  (λ x y z → sym (D.Plane.plane-associator x y z))
open Double public using (multiply; module Mixed)
encode : Space → S₊ 7
encode = fst chart

module On (k : ℕ) where
  private
    n = fst (P.power k) north
    s = fst (P.power k) south

  read : Space → Path (typ P.K) n s
  read z = meridian k (encode z)

  module R = JoinRotation.On Q u (typ P.K) s
  module T = R.Product n read multiply Double.unit-left Double.unit-right
  open T public using (Action; rotate; mixed; Test; first-axis; second-axis; third-axis; fourth-axis)

  private
    left : (x y : Space) →
      (read y ∙ sym (read origin)) ∙ read x ≡
      (read y ∙ sym (meridian k (ptSn 7))) ∙ read x
    left x y = cong (λ z → (read y ∙ sym (meridian k z)) ∙ read x) (snd Product.coordinates)

    right : (x y : Space) →
      meridian k (D.Octonion.octonion-product (encode x) (encode y)) ≡ read (multiply x y)
    right x y = cong read (cong₂ multiply (retEq chart x) (retEq chart y))

  abstract
    action : MultiplicationLaw k → Action
    action h x y = left x y ∙ h (encode x) (encode y) ∙ right x y

    reverse : Action → MultiplicationLaw k
    reverse h a b = let x = invEq chart a
                        y = invEq chart b
                        p : LawAt k (encode x) (encode y)
                        p = sym (left x y) ∙ h x y ∙ sym (right x y)
                    in subst (λ z → LawAt k z b) (secEq chart a)
                      (subst (LawAt k (encode x)) (secEq chart b) p)

    reduce : MultiplicationLaw k → Test
    reduce h = T.reduce (action h)

    restore : Test → MultiplicationLaw k
    restore t = reverse (T.restore t)
