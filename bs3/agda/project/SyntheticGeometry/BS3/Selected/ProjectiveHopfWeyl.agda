{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveHopfWeyl where

-- The actual selected complex Hopf projection intertwines right
-- multiplication by the original quaternion j with reversal of its
-- suspension poles.  The longitude proof uses its own right-translation
-- inverse, and the whole join-edge calculation is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.Sn.Properties as Sn
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.Selected.HopfStage
import SyntheticGeometry.BS3.Selected.HopfProjection as P
import SyntheticGeometry.BS3.Selected.NormalizerAction as W

module H = P.Complex using (longitude; picture; projection; projection-picture; north; south; module H)

ratio-equation : (a b : C) → multiply (H.longitude a b) a ≡ b
ratio-equation a b = secEq (H.H.right a) b

private
  commutative : (a b : C) → multiply a b ≡ multiply b a
  commutative a b = cong decode (Sn.commS¹ (encode a) (encode b))

  reflected-equation : (a b : C)
    → multiply (H.longitude a b) (conjugate b) ≡ conjugate a
  reflected-equation a b =
    cong (λ c → multiply v (conjugate c)) (sym (ratio-equation a b))
    ∙ cong (multiply v) (conjugate-product v a)
    ∙ cong (multiply v) (commutative (conjugate a) (conjugate v))
    ∙ sym (associate v (conjugate v) (conjugate a))
    ∙ cong (λ z → multiply z (conjugate a))
      (commutative v (conjugate v) ∙ conjugate-inverse v)
    ∙ unit-left (conjugate a)
    where v = H.longitude a b

ratio-reflect : (a b : C)
  → H.longitude (conjugate b) (conjugate a) ≡ H.longitude a b
ratio-reflect a b = isoFunInjective (equivToIso (H.H.right (conjugate b))) _ _
  (ratio-equation (conjugate b) (conjugate a) ∙ sym (reflected-equation a b))

draw-bare : (x : QuaternionicSpace) → H.picture (W.bare x) ≡ S.invSusp (H.picture x)
draw-bare (J.inl a) = refl
draw-bare (J.inr b) = refl
draw-bare (J.push a b i) j = S.merid (ratio-reflect a b j) (~ i)

weyl-projection : (x : QuaternionicSpace)
  → H.projection (W.weyl x) ≡ S.invSusp (H.projection x)
weyl-projection x = H.projection-picture (W.weyl x)
  ∙ cong H.picture (W.weyl-bare x) ∙ draw-bare x
  ∙ sym (cong S.invSusp (H.projection-picture x))

Base : Type₀
Base = S.Susp C
Base∙ : Pointed₀
Base∙ = Base , S.north

eta : S₊ 3 → Base
eta x = H.projection (invEq (join-circles-sphere3 .fst) x)
eta-pointed : S₊∙ 3 →∙ Base∙
eta-pointed = eta , cong H.projection inverse-point ∙ H.north C-point

j : S₊ 3
j = join-circles-sphere3 .fst .fst W.j
south-value : eta j ≡ S.south
south-value = cong H.projection (retEq (join-circles-sphere3 .fst) W.j)
  ∙ H.south C-point

right-j : (a : S₊ 3) → eta (sphere3-multiply a j) ≡ S.invSusp (eta a)
right-j a = cong H.projection (retEq (join-circles-sphere3 .fst)
    (quaternionic-multiply x (invEq (join-circles-sphere3 .fst) j)))
  ∙ cong (λ y → H.projection (quaternionic-multiply x y))
    (retEq (join-circles-sphere3 .fst) W.j)
  ∙ cong H.projection (W.weyl-is-right-j x)
  ∙ weyl-projection x
  where x = invEq (join-circles-sphere3 .fst) a
