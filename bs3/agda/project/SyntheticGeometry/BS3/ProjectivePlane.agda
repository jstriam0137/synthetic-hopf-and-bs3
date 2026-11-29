{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.ProjectivePlane where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration
open import Cubical.HITs.RPn.Base using (2-EltType₀; Bool*)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Join
open import Cubical.HITs.S1 using (S¹; base; isGroupoidS¹)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.Sn.Base
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.Sn.Multiplication as SphereJoin
open import Cubical.HITs.Truncation using (∣_∣ₕ)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.Homotopy.Hopf as Hopf

open import SyntheticGeometry.ConnectedCover
open import SyntheticGeometry.BS3.TruncatedMaps

-- This is the BAut(Bool) / fiberwise triple-join model used in the Rocq
-- source.  It is not identified by fiat with Cubical's separate RP² HIT.
TwoPointSets : Type₁
TwoPointSets = 2-EltType₀

two-point-origin : TwoPointSets
two-point-origin = Bool*

carrier-set : (T : TwoPointSets) → isSet (fst T)
carrier-set T = PT.rec isPropIsSet
  (λ e → isOfHLevelRespectEquiv 2 (invEquiv e) isSetBool) (snd T)

two-point-sets-groupoid : isGroupoid TwoPointSets
two-point-sets-groupoid T U = isOfHLevelRespectEquiv 2
  (Σ≡PropEquiv (λ _ → PT.squash₁))
  (isOfHLevel≡ 2 (carrier-set T) (carrier-set U))

plane-family : TwoPointSets → Type₀
plane-family T = Join.join (fst T) (Join.join (fst T) (fst T))

origin-fiber-sphere : plane-family two-point-origin ≃ S₊ 2
origin-fiber-sphere = compEquiv
  (isoToEquiv (Join.Iso→joinIso (idIso {A = Bool}) (SphereJoin.IsoSphereJoin 0 0)))
  (isoToEquiv (SphereJoin.IsoSphereJoin 0 1))

sphere-to-plane-fiber : S₊ 2 ≃ plane-family two-point-origin
sphere-to-plane-fiber = invEquiv origin-fiber-sphere

Plane : Type₁
Plane = Σ TwoPointSets plane-family

plane-point : Plane
plane-point = two-point-origin , fst sphere-to-plane-fiber north

Plane∙ : Pointed (ℓ-suc ℓ-zero)
Plane∙ = Plane , plane-point

antipodal-cover-classifier : Plane → TwoPointSets
antipodal-cover-classifier = fst

projective-plane-double-cover : S₊ 2 ≃ fiber antipodal-cover-classifier two-point-origin
projective-plane-double-cover = compEquiv sphere-to-plane-fiber
  (invEquiv (fiberEquiv plane-family two-point-origin))

axis-sphere-to-plane : S₊ 2 → Plane
axis-sphere-to-plane x = two-point-origin , fst sphere-to-plane-fiber x

axis-sphere-to-plane-truncated : isOfHLevelFun 2 axis-sphere-to-plane
axis-sphere-to-plane-truncated = truncated-composite 2
  (fst sphere-to-plane-fiber) (fiber-inclusion plane-family two-point-origin)
  (λ y → isContr→isOfHLevel 2 (snd sphere-to-plane-fiber .equiv-proof y))
  (inclusion-truncated plane-family two-point-origin 2 two-point-sets-groupoid)

module CircleHopf = Hopf.S¹Hopf

hopf-fiber-groupoid : (b : S₊ 2) → isGroupoid (CircleHopf.HopfSuspS¹ b)
hopf-fiber-groupoid north = isGroupoidS¹
hopf-fiber-groupoid south = isGroupoidS¹
hopf-fiber-groupoid (merid x i) =
  isProp→PathP {B = λ j → isGroupoid (CircleHopf.HopfSuspS¹ (merid x j))}
    (λ _ → isPropIsOfHLevel 3) isGroupoidS¹ isGroupoidS¹ i

hopf-projection-truncated : isOfHLevelFun 3 (fst {B = CircleHopf.HopfSuspS¹})
hopf-projection-truncated b = isOfHLevelRespectEquiv 3
  (invEquiv (fiberEquiv CircleHopf.HopfSuspS¹ b)) (hopf-fiber-groupoid b)

complex-hopf-to-plane : CircleHopf.TotalHopf → Plane
complex-hopf-to-plane = axis-sphere-to-plane ∘ fst

complex-hopf-to-plane-truncated : isOfHLevelFun 3 complex-hopf-to-plane
complex-hopf-to-plane-truncated = truncated-composite 3 fst axis-sphere-to-plane
  hopf-projection-truncated
  (λ y → isOfHLevelSuc 2 (axis-sphere-to-plane-truncated y))

complex-total-connected : isConnected 4 CircleHopf.TotalHopf
complex-total-connected = subst (isConnected 4)
  (isoToPath CircleHopf.IsoS³TotalHopf) (sphereConnected 3)

complex-total-point : CircleHopf.TotalHopf
complex-total-point = north , base

private
  module Comparison = TruncatedMap 3 complex-hopf-to-plane
    complex-hopf-to-plane-truncated
  module ConnectedComparison = Comparison.ConnectedSource
    complex-total-connected complex-total-point

complex-total-cover-equiv :
  (CircleHopf.TotalHopf , complex-total-point) ≃∙
  (Cover 4 Plane ∣ plane-point ∣ₕ , (plane-point , refl))
complex-total-cover-equiv = ConnectedComparison.connected-source-equiv
  , ConnectedComparison.connected-source-point

complex-total-sphere-equiv : (CircleHopf.TotalHopf , complex-total-point) ≃∙ S₊∙ 3
complex-total-sphere-equiv = invEquiv (isoToEquiv CircleHopf.IsoS³TotalHopf) , refl

projective-plane-connected-cover :
  (Cover 4 Plane ∣ plane-point ∣ₕ , (plane-point , refl)) ≃∙ S₊∙ 3
projective-plane-connected-cover = compEquiv∙
  (invEquiv∙ complex-total-cover-equiv) complex-total-sphere-equiv
