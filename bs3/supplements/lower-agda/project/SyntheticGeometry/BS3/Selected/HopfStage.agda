{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.HopfStage where

-- Native HopfStage.v: the original suspension circle imaginaroid feeds
-- the specified Cayley--Dickson join product.  Its mixed cell is exported
-- intact for the selected longitude/cap comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
import SyntheticGeometry.BS3.CayleyDickson as CD
import SyntheticGeometry.BS3.HopfJoin as Hopf
open import SyntheticGeometry.BS3.Selected.Circle public

module Quaternionic = CD.Double Real circle-imaginaroid associate

QuaternionicSpace : Type₀
QuaternionicSpace = J.join C C
QuaternionicPointed : Pointed₀
QuaternionicPointed = QuaternionicSpace , J.inl C-point
quaternionic-multiply : QuaternionicSpace → QuaternionicSpace → QuaternionicSpace
quaternionic-multiply = Quaternionic.multiply
quaternionic-unit-left : (x : QuaternionicSpace) → quaternionic-multiply (J.inl C-point) x ≡ x
quaternionic-unit-left = Quaternionic.unit-left
quaternionic-unit-right : (x : QuaternionicSpace) → quaternionic-multiply x (J.inl C-point) ≡ x
quaternionic-unit-right = Quaternionic.unit-right

abstract
  join-circles-sphere3 : QuaternionicPointed ≃∙ S₊∙ 3
  join-circles-sphere3 = compEquiv∙
    (JM.map-equiv (circle-coordinate .fst) (circle-coordinate .fst) , refl)
    (joinSphereEquiv∙ 1 1)

  quaternionic-connected : isConnected 2 QuaternionicSpace
  quaternionic-connected = isConnectedRetractFromIso 2
    (equivToIso (join-circles-sphere3 .fst)) (isConnectedSubtr 2 2 (sphereConnected 3))

inverse-point : invEq (join-circles-sphere3 .fst) (ptSn 3) ≡ J.inl C-point
inverse-point = invEquiv∙ join-circles-sphere3 .snd

sphere3-multiply : S₊ 3 → S₊ 3 → S₊ 3
sphere3-multiply x y = join-circles-sphere3 .fst .fst
  (quaternionic-multiply (invEq (join-circles-sphere3 .fst) x)
    (invEq (join-circles-sphere3 .fst) y))

abstract
  sphere3-unit-left : (x : S₊ 3) → sphere3-multiply (ptSn 3) x ≡ x
  sphere3-unit-left x = cong (join-circles-sphere3 .fst .fst)
    (cong (λ z → quaternionic-multiply z (invEq (join-circles-sphere3 .fst) x)) inverse-point
      ∙ quaternionic-unit-left (invEq (join-circles-sphere3 .fst) x))
    ∙ secEq (join-circles-sphere3 .fst) x
  sphere3-unit-right : (x : S₊ 3) → sphere3-multiply x (ptSn 3) ≡ x
  sphere3-unit-right x = cong (join-circles-sphere3 .fst .fst)
    (cong (quaternionic-multiply (invEq (join-circles-sphere3 .fst) x)) inverse-point
      ∙ quaternionic-unit-right (invEq (join-circles-sphere3 .fst) x))
    ∙ secEq (join-circles-sphere3 .fst) x

module Fibration = Hopf.Construction (S₊∙ 3) sphere3-multiply
  sphere3-unit-left sphere3-unit-right (isConnectedSubtr 2 2 (sphereConnected 3))
  using (Family; pointed-total)

quaternionic-hopf : S₊ 4 → Type₀
quaternionic-hopf = Fibration.Family
quaternionic-hopf-fiber : quaternionic-hopf S.north ≃ S₊ 3
quaternionic-hopf-fiber = idEquiv _

abstract
  quaternionic-hopf-total : (Σ (S₊ 4) quaternionic-hopf , (S.north , ptSn 3)) ≃∙ S₊∙ 7
  quaternionic-hopf-total = compEquiv∙ Fibration.pointed-total (joinSphereEquiv∙ 3 3)
  inverse-total-point : invEq (quaternionic-hopf-total .fst) (ptSn 7) ≡ (S.north , ptSn 3)
  inverse-total-point = invEquiv∙ quaternionic-hopf-total .snd

quaternionic-hopf-map : S₊∙ 7 →∙ S₊∙ 4
quaternionic-hopf-map = (λ x → fst (invEq (quaternionic-hopf-total .fst) x)) ,
  cong fst inverse-total-point
quaternionic-hopf-map-fiber :
  (fiber (quaternionic-hopf-map .fst) S.north , (ptSn 7 , quaternionic-hopf-map .snd)) ≃∙ S₊∙ 3
quaternionic-hopf-map-fiber .fst = compEquiv
  (Σ-cong-equiv-fst (invEquiv (quaternionic-hopf-total .fst)))
  (Fib.fiberEquiv quaternionic-hopf S.north)
quaternionic-hopf-map-fiber .snd = fromPathP (λ i → snd (inverse-total-point i))

quaternionic-hopf-all-fibers : (x : S₊ 4)
  → PT.∥ fiber (quaternionic-hopf-map .fst) x ≃ S₊ 3 ∥₁
quaternionic-hopf-all-fibers x = Tr.rec PT.squash₁
  (λ p → subst (λ x → PT.∥ fiber (quaternionic-hopf-map .fst) x ≃ S₊ 3 ∥₁)
    p PT.∣ quaternionic-hopf-map-fiber .fst ∣₁)
  (isConnectedPath 1 (isConnectedSubtr 2 3 (sphereConnected 4)) S.north x .fst)
