{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.SuspendedComplexHopf where

-- A chosen square-nullhomotopy after the actual selected Hopf map.
-- Right multiplication along the explicit unit-to-j arc supplies the
-- reflection homotopy; the antipodal Hopf calculation is the retained
-- longitude/Weyl calculation, not an independent sphere probe.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.SuspensionInversion as Inversion
open import SyntheticGeometry.BS3.Selected.HopfStage
open import SyntheticGeometry.BS3.Selected.ProjectiveHopfWeyl
  using (Base; Base∙; eta; eta-pointed; j; right-j)

unit-to-j : ptSn 3 ≡ j
unit-to-j = sym (join-circles-sphere3 .snd)
  ∙ cong (join-circles-sphere3 .fst .fst) (J.push C-point C-point)

hopf-reflection : (x : S₊ 3) → S.invSusp (eta x) ≡ eta x
hopf-reflection x = sym (right-j x)
  ∙ cong eta (cong (sphere3-multiply x) (sym unit-to-j) ∙ sphere3-unit-right x)

pullback-square : ∀ {ℓA ℓY} {A : Type ℓA} (Y : Pointed ℓY)
  (f : A → Base → pt Y ≡ pt Y)
  (at-north : (a : A) → f a S.north ≡ refl)
  → (a : A) (x : S₊ 3) → f a (eta x) ∙ f a (eta x) ≡ refl
pullback-square Y f at-north a x =
  cong (f a (eta x) ∙_) (cong (f a) (sym (hopf-reflection x)))
  ∙ cong (f a (eta x) ∙_)
    (Inversion.Based.suspension-inversion C-point (pt Y) (f a) (at-north a) (eta x))
  ∙ rCancel (f a (eta x))

base-coordinate : Base∙ ≃∙ S₊∙ 2
base-coordinate = isoToEquiv (S.congSuspIso circle-iso) , refl

sphere-eta : S₊∙ 3 →∙ S₊∙ 2
sphere-eta = (base-coordinate .fst .fst ∘ eta) ,
  cong (base-coordinate .fst .fst) (eta-pointed .snd)

sphere-reflection : (x : S₊ 3) → S.invSusp (sphere-eta .fst x) ≡ sphere-eta .fst x
sphere-reflection x = commute (eta x) ∙ cong (base-coordinate .fst .fst) (hopf-reflection x)
  where
  commute : (z : Base) → S.invSusp (base-coordinate .fst .fst z)
    ≡ base-coordinate .fst .fst (S.invSusp z)
  commute S.north = refl
  commute S.south = refl
  commute (S.merid c i) = refl

sphere-pullback-square : ∀ {ℓA ℓY} {A : Type ℓA} (Y : Pointed ℓY)
  (f : A → S₊ 2 → pt Y ≡ pt Y)
  (at-north : (a : A) → f a S.north ≡ refl)
  → (a : A) (x : S₊ 3) → f a (sphere-eta .fst x) ∙ f a (sphere-eta .fst x) ≡ refl
sphere-pullback-square Y f at-north =
  pullback-square Y (λ a z → f a (base-coordinate .fst .fst z)) at-north
