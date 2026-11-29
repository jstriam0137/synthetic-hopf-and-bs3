{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisDisks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; _≟_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (neq₀₁; neq₀₂)
import SyntheticGeometry.Cellular.CapLabels as C
open import SyntheticGeometry.Cellular.FlagSubcomplex
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.MarkedShapeInduction
open import SyntheticGeometry.BS3.Octahedral.AxisColor
open import SyntheticGeometry.BS3.Octahedral.CapCoordinates using (axis-keep; axis-cap-contractible)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

module Standard = Coloring S.Axis (λ _ → Bool) axis-discrete S.x₀

standard-keep : (s : Bool) (v : S.Incidence.Vertex S.Axis (λ _ → Bool))
  → C.keep _≟_ Standard.color s v ≡ axis-keep s v
standard-keep true (inl (S.x₀ , true)) = refl
standard-keep true (inl (S.x₀ , false)) = refl
standard-keep false (inl (S.x₀ , true)) = refl
standard-keep false (inl (S.x₀ , false)) = refl
standard-keep s (inl (S.x₁ , b)) = refl
standard-keep s (inl (S.x₂ , b)) = refl
standard-keep s (inr (inl (S.x₀ , w))) = refl
standard-keep s (inr (inl (S.x₁ , w))) with s | w (S.x₀ , neq₀₁)
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl
standard-keep s (inr (inl (S.x₂ , w))) with s | w (S.x₀ , neq₀₂)
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl
standard-keep s (inr (inr f)) with s | f S.x₀
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl

AxisDiskProperty : (A : Type) → (A → Type) → A → Type
AxisDiskProperty A L i = (di : Discrete A) (ds : Discrete (L i)) (s : L i)
  → isContr (Subcomplex.Realization (F.Signed.presentation A L) (C.keep ds (Coloring.color A L di i) s))

canonical-disks : (s : Bool)
  → isContr (Subcomplex.Realization F.Standard.presentation (C.keep _≟_ Standard.color s))
canonical-disks s = subst isContr
  (cong (Subcomplex.Realization F.Standard.presentation) (sym (funExt (standard-keep s))))
  (axis-cap-contractible s)

standard-disks : AxisDiskProperty S.Axis (λ _ → Bool) S.x₀
standard-disks di = subst
  (λ di → (ds : Discrete Bool) (s : Bool)
    → isContr (Subcomplex.Realization F.Standard.presentation
      (C.keep ds (Coloring.color S.Axis (λ _ → Bool) di S.x₀) s)))
  (isPropDiscrete axis-discrete di)
  (λ ds → subst
    (λ ds → (s : Bool) → isContr (Subcomplex.Realization F.Standard.presentation (C.keep ds Standard.color s)))
    (isPropDiscrete _≟_ ds) canonical-disks)

module Normalize = Marked AxisDiskProperty standard-disks

axis-disks : {A : Type} (L : A → Type) → PT.∥ A ≃ S.Axis ∥₁
  → ((j : A) → PT.∥ L j ≃ Bool ∥₁) → (i : A) → AxisDiskProperty A L i
axis-disks = Normalize.merely
  (λ A L i → isPropΠ λ di → isPropΠ λ ds → isPropΠ λ s → isPropIsContr)

torsor-axis-disks : (U : Base) (i : Axes U) → AxisDiskProperty (Axes U) (Signs U) i
torsor-axis-disks U = axis-disks (Signs U)
  (PT.map (λ e → compEquiv e axis-flags-equiv) (axes-locally U)) (signs-locally U)
