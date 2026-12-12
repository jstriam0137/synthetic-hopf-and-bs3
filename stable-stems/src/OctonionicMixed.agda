{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicMixed where

-- The marked multiplication law is equivalent, for purposes of
-- inhabitation, to a single family of contractions on four S³ inputs.
-- Each coordinate axis contracts without a hypothesis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp.Base using (north)
open import BS3OctonionicProjection using (projection)
open import BS3OctonionicLaw using (MultiplicationLaw; LawAt; meridian; module Faces)
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import CofiberLoopPower
import MixedJoin

private
  module D = Supplements.Construction Polar.agreement
  module P = CofiberLoopPower.On 14 (S₊∙ 8) projection
  module T = MixedJoin.Loops (S₊ 3) (ptSn 3)
  coordinates = fst (joinSphereEquiv∙ 3 3)
  encode = fst coordinates

module On (k : ℕ) where
  center = fst (P.power k) north
  Y = Path (typ P.K) center center

  defect : S₊ 7 → S₊ 7 → Y
  defect a x = ((meridian k x ∙ sym (meridian k (ptSn 7))) ∙ meridian k a)
    ∙ sym (meridian k (D.Octonion.octonion-product a x))

  private
    abstract
      close : (a x : S₊ 7) → LawAt k a x → defect a x ≡ refl
      close a x p = let w = meridian k (D.Octonion.octonion-product a x)
                    in cong (_∙ sym w) p ∙ rCancel w

      read : (a x : S₊ 7) → defect a x ≡ refl → LawAt k a x
      read a x = MixedJoin.cancel ((meridian k x ∙ sym (meridian k (ptSn 7))) ∙ meridian k a)
        (meridian k (D.Octonion.octonion-product a x))

  F : T.Space → T.Space → Y
  F a x = defect (encode a) (encode x)

  base = F T.origin T.origin

  abstract
    base-path : base ≡ refl
    base-path = close (encode T.origin) (encode T.origin) (Faces.left-first k (ptSn 3) (encode T.origin))

    left : (x : T.Space) → F T.origin x ≡ base
    left x = close (encode T.origin) (encode x) (Faces.left-first k (ptSn 3) (encode x)) ∙ sym base-path

    right : (a : T.Space) → F a T.origin ≡ base
    right a = close (encode a) (encode T.origin) (Faces.left-second k (encode a) (ptSn 3)) ∙ sym base-path

  module M = MixedJoin.On (S₊ 3) (ptSn 3) Y F left right
  open M public using (mixed; Test; row; first-axis; second-axis; third-axis; fourth-axis)

  abstract
    reduce : MultiplicationLaw k → Test
    reduce h = M.reduce λ a x → close (encode a) (encode x) (h (encode a) (encode x)) ∙ sym base-path

    restore : Test → MultiplicationLaw k
    restore t a x = read a x (sym (cong₂ defect (secEq coordinates a) (secEq coordinates x))
      ∙ M.restore t (invEq coordinates a) (invEq coordinates x) ∙ base-path)
