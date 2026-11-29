{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveCriterion where

-- Actual connected-cover cursor criterion.  The same contractible
-- bundle that supplies the selected loop coordinate supplies every
-- cursor and its calibration.  An ordinary projective action preserving
-- the projected original product therefore produces its loop comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.ConnectedCover as Cover
import SyntheticGeometry.BS3.TorusFiber as Transport
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane; plane-point)
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveCoverChart as Hemisphere
import SyntheticGeometry.BS3.Selected.ProjectiveCover as Null
import SyntheticGeometry.BS3.Selected.OrbitTorusReading as Orbit
import SyntheticGeometry.BS3.Selected.ProjectedProduct as Projected
import SyntheticGeometry.BS3.Selected.CayleyDicksonAttachment as Attachment

module PlaneVertex {ℓB ℓP : Level} (B : Pointed ℓB) (P : typ B → Type ℓP)
  (contract : isContr (Σ (typ B) P)) (p₀ : P (pt B))
  (plane : Tr.∥ Plane ∥ 4 → typ B) (plane-pointed : plane Tr.∣ plane-point ∣ ≡ pt B)
  (plane-chart : (b : Tr.∥ Plane ∥ 4) → P (plane b) ≃ Cover.Cover 4 Plane b)
  (plane-point-chart : plane-chart Tr.∣ plane-point ∣ .fst (subst P (sym plane-pointed) p₀)
    ≡ (plane-point , refl)) where

  module Reading = Orbit.PlaneVertex B P contract p₀ plane plane-pointed plane-chart plane-point-chart
    using (selected; baseline; pointed-baseline-comparison)
  open Reading using (selected; baseline; pointed-baseline-comparison) public
  module T = Transport.Family P (pt B) p₀ contract using (transport-equiv)
  module Attaching = Attachment.Construction B selected
    using (Product; Null; attaching; null-from-product; agreement-from-null)

  origin : Tr.∥ Plane ∥ 4
  origin = Tr.∣ plane-point ∣
  coordinate : (x : S₊ 3) → Cover.Cover 4 Plane origin
  coordinate = Orbit.selected-cover .fst .fst
  projection : S₊ 3 → Plane
  projection x = coordinate x .fst
  projection-beta : (x : S₊ 3)
    → projection x ≡ Hemisphere.cover (Hopf.sphere-eta .fst x)
  projection-beta = Orbit.selected-cover-projection

  read-equivalence : (k : Tr.∥ Plane ∥ 4)
    → Cover.Cover 4 Plane k ≃ (pt B ≡ plane k)
  read-equivalence k = compEquiv (invEquiv (plane-chart k))
    (invEquiv (T.transport-equiv (plane k)))
  read : (k : Tr.∥ Plane ∥ 4) → Cover.Cover 4 Plane k → pt B ≡ plane k
  read k = read-equivalence k .fst
  cursor : (y : Plane) → pt B ≡ plane Tr.∣ y ∣
  cursor y = read Tr.∣ y ∣ (y , refl)

  read-paths : (y : Plane) (k : Tr.∥ Plane ∥ 4) (s : Tr.∣ y ∣ ≡ k)
    → cursor y ∙ cong plane s ≡ read k (y , s)
  read-paths y k s = J
    (λ k s → cursor y ∙ cong plane s ≡ read k (y , s))
    (sym (rUnit (cursor y))) s

  calibration : (x : S₊ 3)
    → (cursor (projection x) ∙ cong plane (coordinate x .snd)) ∙ plane-pointed
      ≡ selected .fst .fst x
  calibration x = cong (_∙ plane-pointed)
    (read-paths (projection x) origin (coordinate x .snd))

  ProjectedProduct : Type₁
  ProjectedProduct = Σ[ L ∈ (S₊ 3 → Plane → Plane) ]
    ((a x : S₊ 3) → L a (Hemisphere.cover (Hopf.sphere-eta .fst x))
      ≡ Hemisphere.cover (Hopf.sphere-eta .fst (Stage.sphere3-multiply a x)))

  private
    kills : (f : Plane → typ (Ω B)) (x : S₊ 3)
      → f (projection x) ≡ f (projection (ptSn 3))
    kills f x = cong f (projection-beta x)
      ∙ Null.LoopTarget.selected-projective-hopf-null B f x
      ∙ sym (Null.LoopTarget.selected-projective-hopf-null B f (ptSn 3))
      ∙ sym (cong f (projection-beta (ptSn 3)))

  from-projected-product : ProjectedProduct → Attaching.Product
  from-projected-product (L , h) = D.agreement kills
    where
    at-projection : (a x : S₊ 3) → L a (projection x) ≡ projection (Stage.sphere3-multiply a x)
    at-projection a x = cong (L a) (projection-beta x) ∙ h a x
      ∙ sym (projection-beta (Stage.sphere3-multiply a x))
    module D = Projected.Descent B plane projection origin (λ x → coordinate x .snd)
      plane-pointed cursor selected calibration L at-projection using (agreement)

  attaching-null : ProjectedProduct → Attaching.Null
  attaching-null p = Attaching.null-from-product (from-projected-product p)

  Model : Type (ℓ-max (ℓ-suc ℓ-zero) ℓB)
  Model = Σ[ k ∈ Tr.∥ Plane ∥ 4 ] (pt B ≡ plane k)
  model : Plane ≃ Model
  model = compEquiv (Fib.totalEquiv (Tr.∣_∣ₕ {n = 4}))
    (Σ-cong-equiv-snd read-equivalence)

  at-origin : (pt B ≡ plane origin) → Model
  at-origin p = origin , p

  coordinate-path : (x : S₊ 3)
    → model .fst (projection x) ≡ (origin , read origin (coordinate x))
  coordinate-path x = ΣPathP (coordinate x .snd , λ i →
    read (coordinate x .snd i) (projection x , λ j → coordinate x .snd (i ∧ j)))

  translate : S₊ 3 → Model → Model
  translate a (k , p) = k , selected .fst .fst a ∙ p
  projective-translation : S₊ 3 → Plane → Plane
  projective-translation a y = invEq model (translate a (model .fst y))

  translation-coordinate : (a x y : S₊ 3)
    → selected .fst .fst a ∙ selected .fst .fst x ≡ selected .fst .fst y
    → projective-translation a (projection x) ≡ projection y
  translation-coordinate a x y h = isoFunInjective (equivToIso model) _ _
    (secEq model (translate a (model .fst (projection x)))
      ∙ cong (translate a) (coordinate-path x)
      ∙ cong at-origin path-reading
      ∙ sym (coordinate-path y))
    where
    path-reading : selected .fst .fst a ∙ read origin (coordinate x) ≡ read origin (coordinate y)
    path-reading = isoFunInjective (equivToIso (compPathrEquiv plane-pointed)) _ _
      (sym (assoc (selected .fst .fst a) (read origin (coordinate x)) plane-pointed) ∙ h)

  translation-north : (a : S₊ 3)
    → projective-translation a (Hemisphere.cover S.north)
      ≡ Hemisphere.cover (Hopf.sphere-eta .fst a)
  translation-north a = cong (projective-translation a)
      (cong Hemisphere.cover (sym (Hopf.sphere-eta .snd)) ∙ sym (projection-beta (ptSn 3)))
    ∙ translation-coordinate a (ptSn 3) a
        (cong (selected .fst .fst a ∙_) (selected .snd) ∙ sym (rUnit (selected .fst .fst a)))
    ∙ projection-beta a

  from-product : Attaching.Product → ProjectedProduct
  from-product p = projective-translation , λ a x →
    cong (projective-translation a) (sym (projection-beta x))
      ∙ translation-coordinate a x (Stage.sphere3-multiply a x) (sym (p a x))
      ∙ projection-beta (Stage.sphere3-multiply a x)

  criterion : (ProjectedProduct → Attaching.Product) × (Attaching.Product → ProjectedProduct)
  criterion = from-projected-product , from-product
