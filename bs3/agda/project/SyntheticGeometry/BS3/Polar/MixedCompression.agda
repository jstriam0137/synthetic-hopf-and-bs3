{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.MixedCompression where

-- The literal two-ray compression of the actual mixed incidence graph.
-- Only its isEquiv proof will be normalized to finite coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fans
import SyntheticGeometry.BS3.Physical.HexagonSectorCriterion as Sector
import SyntheticGeometry.BS3.Polar.FanData as F

module Construction (A Side : Type₀) (L : A → Type₀) (side-of : (j : A) → L j → Side)
  (axis-dec : Discrete A) (corner-dec : Discrete (M.Model.Corner A Side L side-of))
  (normal : M.Model.Corner A Side L side-of) where
  module Model = M.Model A Side L side-of using (Corner; Face; Dart; corner; face; Polygon)
  i : A
  i = normal .fst .fst

  normal-bit : Model.Corner → Bool
  normal-bit c with corner-dec c normal
  ... | yes _ = true
  ... | no _ = false

  normal-at-normal : normal-bit normal ≡ true
  normal-at-normal with corner-dec normal normal
  ... | yes _ = refl
  ... | no n = Empty.rec (n refl)

  normal-bit-comparison : (label : Model.Corner → Bool) → label normal ≡ true
    → ((c : Model.Corner) → label c ≡ true → c ≡ normal)
    → (c : Model.Corner) → normal-bit c ≡ label c
  normal-bit-comparison label at-normal only c with corner-dec c normal
  ... | yes p = sym (cong label p ∙ at-normal)
  ... | no n = false-read (label c) (λ p → n (only c p))
    where
    false-read : (b : Bool) → (b ≡ true → Empty.⊥) → false ≡ b
    false-read false n = refl
    false-read true n = Empty.rec (n refl)

  corner-color : Model.Corner → Bool ⊎ L i
  corner-color ((m , u) , p) with axis-dec m i
  ... | yes _ = inl (normal-bit ((m , u) , p))
  ... | no n = inr (u (i , λ q → n (sym q)))

  corner-color-comparison : (label : S.Incidence.Vertex A L → Bool)
    → ((c : Model.Corner) → normal-bit c ≡ label (inr (inl (c .fst))))
    → (c : Model.Corner) → corner-color c
      ≡ Sector.Coordinates.corner-color A L i axis-dec label (c .fst)
  corner-color-comparison label same c@((m , u) , p) with axis-dec m i
  ... | yes q = cong inl (same c)
  ... | no n = refl

  corner-at-normal : corner-color normal ≡ inl true
  corner-at-normal with axis-dec i i
  ... | yes _ = cong inl normal-at-normal
  ... | no n = Empty.rec (n refl)

  side-color : Model.Face → L i
  side-color f = f .fst i

  incidence : (d : Model.Dart)
    → Fans.Coordinates.incident (corner-color (Model.corner d)) (side-color (Model.face d))
  incidence ((f , m) , p , q) with axis-dec m i
  ... | yes _ = tt*
  ... | no _ = refl

  module Graph = Fans.Graph Model.corner Model.face corner-color side-color incidence
    using (diagram; compress; sector; color)
  open Graph public using (compress)

  data-fan : F.Data (L i)
  F.Data.Corner data-fan = Model.Corner
  F.Data.Face data-fan = Model.Face
  F.Data.Dart data-fan = Model.Dart
  F.Data.corner data-fan = Model.corner
  F.Data.face data-fan = Model.face
  F.Data.corner-color data-fan = corner-color
  F.Data.side-color data-fan = side-color
  F.Data.incidence data-fan = incidence

Property : (A Side : Type₀) (L : A → Type₀) → ((j : A) → L j ≃ Side) → Type₀
Property A Side L k = (axis-dec : Discrete A)
  (corner-dec : Discrete (M.Model.Corner A Side L (λ j → k j .fst)))
  (normal : M.Model.Corner A Side L (λ j → k j .fst))
  → isEquiv (Construction.compress A Side L (λ j → k j .fst) axis-dec corner-dec normal)

property-prop : (A Side : Type₀) (L : A → Type₀) (k : (j : A) → L j ≃ Side)
  → isProp (Property A Side L k)
property-prop A Side L k = isPropΠ3 λ _ _ _ → isPropIsEquiv _
