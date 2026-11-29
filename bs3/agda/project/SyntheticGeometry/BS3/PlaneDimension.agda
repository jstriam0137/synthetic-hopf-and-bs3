{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.PlaneDimension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma
import Cubical.HITs.RPn.Base as RP
import Cubical.HITs.Join as Join
import Cubical.HITs.Susp as Susp
import Cubical.HITs.Pushout as Pushout
import Cubical.HITs.Sn.Multiplication as SphereJoin
open import Cubical.HITs.S1.Base using (S¹)
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.PathProjective as PP
open import SyntheticGeometry.BS3.ProjectivePlane

private
  pointed-total-Iso : Iso (Σ TwoPointSets fst) RP.2-EltPointed₀
  Iso.fun pointed-total-Iso ((T , h) , x) = T , x , h
  Iso.inv pointed-total-Iso (T , x , h) = (T , h) , x
  Iso.sec pointed-total-Iso x = refl
  Iso.ret pointed-total-Iso x = refl

pointed-signs-contractible : isContr (Σ TwoPointSets fst)
pointed-signs-contractible = isOfHLevelRespectEquiv 0
  (isoToEquiv (invIso pointed-total-Iso)) RP.isContr-2-EltPointed

-- This is actual transport of the selected false sign.  The equivalence
-- follows from the complete contractible total of pointed two-element
-- types, including its coherence; it does not choose an enumeration.
path-to-sign : (T : TwoPointSets) → (two-point-origin ≡ T) → fst T
path-to-sign T p = subst fst p false

path-sign-fiber : (T : TwoPointSets) (x : fst T)
  → fiber (path-to-sign T) x
    ≃ Path (Σ TwoPointSets fst) (two-point-origin , false) (T , x)
path-sign-fiber T x = ΣPathTransport≃PathΣ (two-point-origin , false) (T , x)

path-to-sign-equiv : (T : TwoPointSets) → (two-point-origin ≡ T) ≃ fst T
fst (path-to-sign-equiv T) = path-to-sign T
snd (path-to-sign-equiv T) .equiv-proof x = isOfHLevelRespectEquiv 0
  (invEquiv (path-sign-fiber T x))
  (isContr→isContrPath pointed-signs-contractible (two-point-origin , false) (T , x))

module Projective = PP.Projective TwoPointSets two-point-origin

path-plane-coordinates : (T : TwoPointSets) → Projective.coordinates 2 T ≃ plane-family T
path-plane-coordinates T = compEquiv
  (isoToEquiv (Join.Iso→joinIso
    (Join.Iso→joinIso (equivToIso (path-to-sign-equiv T)) (equivToIso (path-to-sign-equiv T)))
    (equivToIso (path-to-sign-equiv T))))
  Join.joinAssocDirect

projective-plane-equiv : Projective.HP 2 ≃ Plane
projective-plane-equiv = Σ-cong-equiv-snd path-plane-coordinates

line-circle : Projective.HP 1 ≃ S¹
line-circle = compEquiv Projective.line-suspension
  (compEquiv (isoToEquiv (Susp.congSuspIso (equivToIso (path-to-sign-equiv two-point-origin))))
    (compEquiv Susp.Susp≃joinBool (isoToEquiv (SphereJoin.IsoSphereJoin 0 0))))

first-total-circle : Projective.Total 1 ≃ S¹
first-total-circle = compEquiv (Projective.total-coordinates 1)
  (compEquiv (isoToEquiv (Join.Iso→joinIso
    (equivToIso (path-to-sign-equiv two-point-origin))
    (equivToIso (path-to-sign-equiv two-point-origin))))
    (isoToEquiv (SphereJoin.IsoSphereJoin 0 0)))

module _ (ℓP : Level) where
  line-dimension : D.Dimension ℓP 1 (Projective.HP 1)
  line-dimension = D.along-equiv (invEquiv line-circle) D.circle

  first-total-dimension : D.Dimension ℓP 1 (Projective.Total 1)
  first-total-dimension = D.along-equiv (invEquiv first-total-circle) D.circle

  projective-plane-dimension : D.Dimension ℓP 2 (Projective.HP 2)
  projective-plane-dimension = D.along-equiv
    (invEquiv (Projective.Successor.successor 1))
    (D.pushout 1 (Projective.projection 1) (λ _ → tt)
      first-total-dimension (D.weaken line-dimension) (D.weaken (D.weaken D.unit)))

  plane-dimension : D.Dimension ℓP 2 Plane
  plane-dimension = D.along-equiv projective-plane-equiv projective-plane-dimension

-- A small representative is produced without universe resizing.  This
-- cofiber map is specified by the actual path-projective coordinates;
-- identifying it with a chosen degree-two circle map is a separate claim.
plane-attaching-map : S¹ → S¹
plane-attaching-map x = fst line-circle (Projective.projection 1 (invEq first-total-circle x))

SmallPlane : Type₀
SmallPlane = Pushout.Pushout plane-attaching-map (λ _ → tt)

plane-small-equiv : Plane ≃ SmallPlane
plane-small-equiv = compEquiv (invEquiv projective-plane-equiv)
  (compEquiv (Projective.Successor.successor 1)
    (Pushout.pushoutEquiv (Projective.projection 1) (λ _ → tt)
      plane-attaching-map (λ _ → tt) first-total-circle line-circle (idEquiv Unit)
      (funExt λ x → cong (λ z → fst line-circle (Projective.projection 1 z))
        (sym (retEq first-total-circle x))) refl))

small-plane-dimension : (ℓP : Level) → D.Dimension ℓP 2 SmallPlane
small-plane-dimension ℓP = D.pushout 1 plane-attaching-map (λ _ → tt)
  D.circle (D.weaken D.circle) (D.weaken (D.weaken D.unit))
