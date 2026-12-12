{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3OctonionicLaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; propBiimpl→Equiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
import Cubical.HITs.Join as J
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Susp as S
import Cubical.HITs.PropositionalTruncation as T
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import CofiberLoopPower
import HopfMeridianExtension as Law
import HopfLoopPowerDegree
open import BS3OctonionicProjection using (projection)
open import BS3OctonionicExtension using (Extension; extension-test)

-- In the library's integral sphere coordinate, the adjoint S⁹ → S⁹ of
-- precisely the power used below has signed degree k.
module Bottom = HopfLoopPowerDegree.On 7 14 projection using (adjoint; pointed-calibration; degree)

private
  module D = Supplements.Construction Polar.agreement
  module O = D.Octonion
  module P = CofiberLoopPower.On 14 (S₊∙ 8) projection
  module H = Law.On (S₊∙ 7) O.octonion-product O.octonion-left-unit
    O.octonion-right-unit (isConnectedSubtr 2 6 (sphereConnected 7))
  module Raw (k : ℕ) = H.For (fst O.total) (fst (P.power k))

-- A homotopy on the product S⁷ × S⁷. The factor order follows the chosen
-- left translations in the Hopf family.
meridian : (k : ℕ) (x : S₊ 7) → fst (P.power k) S.north ≡ fst (P.power k) S.south
meridian k x = cong (fst (P.power k)) (S.merid x)

LawAt : ℕ → S₊ 7 → S₊ 7 → Type₀
LawAt k a x = (meridian k x ∙ sym (meridian k (ptSn 7))) ∙ meridian k a
  ≡ meridian k (O.octonion-product a x)

MultiplicationLaw : ℕ → Type₀
MultiplicationLaw k = (a x : S₊ 7) → LawAt k a x

abstract
  read : (k : ℕ) → Extension k → MultiplicationLaw k
  read k = Raw.extension→law k

  extend : (k : ℕ) → MultiplicationLaw k → Extension k
  extend k = Raw.law→extension k

  test : (k : ℕ) → P.Null k ≃ T.∥ MultiplicationLaw k ∥₁
  test k = compEquiv (extension-test k) (propBiimpl→Equiv T.squash₁ T.squash₁
    (T.map (read k)) (T.map (extend k)))

  left-axis : (k : ℕ) (x : S₊ 7) → LawAt k (ptSn 7) x
  left-axis k = Raw.left-axis k

  right-axis : (k : ℕ) (a : S₊ 7) → LawAt k a (ptSn 7)
  right-axis k = Raw.right-axis k

  -- Pointwise mere agreement holds even when the multiple is nonzero.
  pointwise : (k : ℕ) (a x : S₊ 7) → T.∥ LawAt k a x ∥₁
  pointwise k a x = Tr.rec T.squash₁
    (λ p → T.∣ subst (λ b → LawAt k b x) p (left-axis k x) ∣₁)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (ptSn 7) a))

-- Each inclusion S³ → S³ * S³ contracts along join meridians. On each
-- of the four resulting faces the multiplication law holds untruncated.
private
  Q = S₊ 3
  u = ptSn 3
  coordinates = joinSphereEquiv∙ 3 3
  encode = fst (fst coordinates)

  at-left : (a : Q) → ptSn 7 ≡ encode (J.inl a)
  at-left a = sym (snd coordinates) ∙ cong encode (J.push u u ∙ sym (J.push a u))

  at-right : (b : Q) → ptSn 7 ≡ encode (J.inr b)
  at-right b = sym (snd coordinates) ∙ cong encode (J.push u b)

module Faces (k : ℕ) where
  left-first : (a : Q) (x : S₊ 7) → LawAt k (encode (J.inl a)) x
  left-first a x = subst (λ y → LawAt k y x) (at-left a) (left-axis k x)

  right-first : (b : Q) (x : S₊ 7) → LawAt k (encode (J.inr b)) x
  right-first b x = subst (λ y → LawAt k y x) (at-right b) (left-axis k x)

  left-second : (x : S₊ 7) (a : Q) → LawAt k x (encode (J.inl a))
  left-second x a = subst (LawAt k x) (at-left a) (right-axis k x)

  right-second : (x : S₊ 7) (b : Q) → LawAt k x (encode (J.inr b))
  right-second x b = subst (LawAt k x) (at-right b) (right-axis k x)
