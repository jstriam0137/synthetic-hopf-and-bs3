{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.SignedFlags where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Bool using (Bool; not; true; false)

private
  variable
    ℓ ℓY : Level

OtherAxis : (I : Type ℓ) → I → Type ℓ
OtherAxis I m = Σ[ j ∈ I ] ((j ≡ m) → ⊥)

module Incidence (I : Type ℓ) (L : I → Type ℓ) where
  Corner : Type ℓ
  Corner = Σ I L

  Edge : Type ℓ
  Edge = Σ[ m ∈ I ] ((j : OtherAxis I m) → L (fst j))

  Face : Type ℓ
  Face = (i : I) → L i

  Vertex : Type ℓ
  Vertex = Corner ⊎ (Edge ⊎ Face)

  edge-in-face : Face → (m : I) → (j : OtherAxis I m) → L (fst j)
  edge-in-face f m j = f (fst j)

-- Native barycentric flag realization. A chamber is an actual square:
-- its left/right edges are corner→edge and corner→face, its bottom edge
-- is constant, and its top edge is edge→face. No 2-truncation is imposed.
-- This is the signed-axis incidence construction of SignedFlags.v in
-- native cubical form; equivalence with its cone-on-circles presentation
-- is a separate presentation comparison, not asserted here.
data Realization (I : Type ℓ) (L : I → Type ℓ) : Type ℓ where
  vertex : Incidence.Vertex I L → Realization I L
  corner-edge : (m : I) (w : (j : OtherAxis I m) → L (fst j))
    (j : OtherAxis I m)
    → vertex (inl (fst j , w j)) ≡ vertex (inr (inl (m , w)))
  edge-face : (f : (i : I) → L i) (m : I)
    → vertex (inr (inl (m , Incidence.edge-in-face I L f m)))
      ≡ vertex (inr (inr f))
  corner-face : (f : (i : I) → L i) (j : I)
    → vertex (inl (j , f j)) ≡ vertex (inr (inr f))
  chamber : (f : (i : I) → L i) (m : I) (j : OtherAxis I m)
    → Square (corner-edge m (Incidence.edge-in-face I L f m) j)
             (corner-face f (fst j)) refl (edge-face f m)

module MappingOut (I : Type ℓ) (L : I → Type ℓ) (Y : Type ℓY) where
  open Incidence I L

  record Data : Type (ℓ-max ℓ ℓY) where
    field
      points : Vertex → Y
      along-corner-edge : (m : I) (w : (j : OtherAxis I m) → L (fst j))
        (j : OtherAxis I m)
        → points (inl (fst j , w j)) ≡ points (inr (inl (m , w)))
      along-edge-face : (f : Face) (m : I)
        → points (inr (inl (m , edge-in-face f m))) ≡ points (inr (inr f))
      along-corner-face : (f : Face) (j : I)
        → points (inl (j , f j)) ≡ points (inr (inr f))
      fill-chamber : (f : Face) (m : I) (j : OtherAxis I m)
        → Square (along-corner-edge m (edge-in-face f m) j)
                 (along-corner-face f (fst j)) refl (along-edge-face f m)
  open Data

  decode : Data → Realization I L → Y
  decode d (vertex v) = points d v
  decode d (corner-edge m w j i) = along-corner-edge d m w j i
  decode d (edge-face f m i) = along-edge-face d f m i
  decode d (corner-face f j i) = along-corner-face d f j i
  decode d (chamber f m j i k) = fill-chamber d f m j i k

  encode : (Realization I L → Y) → Data
  points (encode g) v = g (vertex v)
  along-corner-edge (encode g) m w j i = g (corner-edge m w j i)
  along-edge-face (encode g) f m i = g (edge-face f m i)
  along-corner-face (encode g) f j i = g (corner-face f j i)
  fill-chamber (encode g) f m j i k = g (chamber f m j i k)

  decode-encode : (g : Realization I L → Y) → decode (encode g) ≡ g
  decode-encode g = funExt λ
    { (vertex v) → refl
    ; (corner-edge m w j i) → refl
    ; (edge-face f m i) → refl
    ; (corner-face f j i) → refl
    ; (chamber f m j i k) → refl
    }

  mapping-out-Iso : Iso (Realization I L → Y) Data
  Iso.fun mapping-out-Iso = encode
  Iso.inv mapping-out-Iso = decode
  Iso.sec mapping-out-Iso d = refl
  Iso.ret mapping-out-Iso = decode-encode

  mapping-out : (Realization I L → Y) ≃ Data
  mapping-out = isoToEquiv mapping-out-Iso

module SignMaps {I : Type ℓ} where
  private
    variable
      L M N : I → Type ℓ

  vertex-map : ((i : I) → L i → M i) → Incidence.Vertex I L → Incidence.Vertex I M
  vertex-map f (inl (i , x)) = inl (i , f i x)
  vertex-map f (inr (inl (m , w))) = inr (inl (m , λ j → f (fst j) (w j)))
  vertex-map f (inr (inr w)) = inr (inr (λ i → f i (w i)))

  map : ((i : I) → L i → M i) → Realization I L → Realization I M
  map f (vertex v) = vertex (vertex-map f v)
  map f (corner-edge m w j i) = corner-edge m (λ k → f (fst k) (w k)) j i
  map f (edge-face w m i) = edge-face (λ j → f j (w j)) m i
  map f (corner-face w j i) = corner-face (λ k → f k (w k)) j i
  map f (chamber w m j i k) = chamber (λ a → f a (w a)) m j i k

  map-identity : (x : Realization I L) → map (λ _ x → x) x ≡ x
  map-identity (vertex (inl (i , x))) = refl
  map-identity (vertex (inr (inl (m , w)))) = refl
  map-identity (vertex (inr (inr w))) = refl
  map-identity (corner-edge m w j i) = refl
  map-identity (edge-face w m i) = refl
  map-identity (corner-face w j i) = refl
  map-identity (chamber w m j i k) = refl

  map-composition : (f : (i : I) → L i → M i) (g : (i : I) → M i → N i)
    (x : Realization I L) → map g (map f x) ≡ map (λ i → g i ∘ f i) x
  map-composition f g (vertex (inl (i , x))) = refl
  map-composition f g (vertex (inr (inl (m , w)))) = refl
  map-composition f g (vertex (inr (inr w))) = refl
  map-composition f g (corner-edge m w j i) = refl
  map-composition f g (edge-face w m i) = refl
  map-composition f g (corner-face w j i) = refl
  map-composition f g (chamber w m j i k) = refl

  map-equivalence : ((i : I) → L i ≃ M i) → Realization I L ≃ Realization I M
  map-equivalence {L = L} {M = M} e =
    isoToEquiv (iso forward backward inverse-section inverse-retraction)
    where
    forward = map (λ i → fst (e i))
    backward = map (λ i → invEq (e i))
    inverse-section : (y : Realization I M) → forward (backward y) ≡ y
    inverse-section y = map-composition (λ i → invEq (e i)) (λ i → fst (e i)) y
      ∙ cong (λ h → map h y) (funExt λ i → funExt (secEq (e i)))
      ∙ map-identity y
    inverse-retraction : (x : Realization I L) → backward (forward x) ≡ x
    inverse-retraction x = map-composition (λ i → fst (e i)) (λ i → invEq (e i)) x
      ∙ cong (λ h → map h x) (funExt λ i → funExt (retEq (e i)))
      ∙ map-identity x

-- The concrete octahedral flag incidence has three axes and two signs.
data Axis : Type where
  x₀ x₁ x₂ : Axis

OctahedralFlags : Type
OctahedralFlags = Realization Axis (λ _ → Bool)

antipodal-sign : Bool → Bool
antipodal-sign = not

not-involutive : (b : Bool) → not (not b) ≡ b
not-involutive false = refl
not-involutive true = refl

antipodal-equivalence : OctahedralFlags ≃ OctahedralFlags
antipodal-equivalence = SignMaps.map-equivalence (λ _ →
  isoToEquiv (iso not not not-involutive not-involutive))

antipode : OctahedralFlags → OctahedralFlags
antipode = fst antipodal-equivalence
