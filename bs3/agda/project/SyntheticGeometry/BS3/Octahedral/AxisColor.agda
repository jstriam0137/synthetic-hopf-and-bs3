{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisColor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt; tt*)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
open import SyntheticGeometry.Cellular.CapLabels using (cap_label; compatible; meets_cap)
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P

module Coloring {ℓ : Level} (A : Type ℓ) (L : A → Type ℓ)
  (discrete : Discrete A) (i : A) where
  module C = S.Incidence A L
  module D = F.Signed A L

  vertex-label : (j : A) → L j → cap_label (L i)
  vertex-label j s with discrete j i
  ... | yes p = inl (subst L p s)
  ... | no _ = inr tt

  edge-label : (m : A) → ((j : S.OtherAxis A m) → L (fst j)) → cap_label (L i)
  edge-label m u with discrete i m
  ... | yes _ = inr tt
  ... | no n = inl (u (i , n))

  color : C.Vertex → cap_label (L i)
  color (inl (j , s)) = vertex-label j s
  color (inr (inl (m , u))) = edge-label m u
  color (inr (inr f)) = inl (f i)

  corner-edge : (m : A) (u : (j : S.OtherAxis A m) → L (fst j))
    (j : A) (n : j ≡ m → Empty.⊥)
    → compatible (vertex-label j (u (j , n))) (edge-label m u)
  corner-edge m u j n with discrete j i
  ... | no _ = tt*
  ... | yes p with discrete i m
  ... | yes q = Empty.rec (n (p ∙ q))
  ... | no n' = fromPathP (cong u (Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) p))

  edge-face : (m : A) (f : (j : A) → L j)
    → compatible (edge-label m (λ j → f (fst j))) (inl (f i))
  edge-face m f with discrete i m
  ... | yes _ = tt*
  ... | no _ = refl

  corner-face : (j : A) (f : (j : A) → L j)
    → compatible (vertex-label j (f j)) (inl (f i))
  corner-face j f with discrete j i
  ... | yes p = fromPathP (cong f p)
  ... | no _ = tt*

  edge-compatible : (e : D.Edges) → compatible (color (D.source e)) (color (D.target e))
  edge-compatible (inl ((m , u) , j , n)) = corner-edge m u j n
  edge-compatible (inr (inl (f , m))) = edge-face m f
  edge-compatible (inr (inr (f , j))) = corner-face j f

  third-open : (a b : cap_label (L i)) (s : L i) → meets_cap a b (inl s)
  third-open (inl _) b s = tt*
  third-open (inr tt) (inl _) s = tt*
  third-open (inr tt) (inr tt) s = tt*

  chamber-meets-cap : (t : D.Triangles)
    → meets_cap (color (D.source (P.Presentation.first D.presentation t)))
      (color (D.target (P.Presentation.first D.presentation t)))
      (color (D.target (P.Presentation.last D.presentation t)))
  chamber-meets-cap ((f , m) , j) = third-open
    (vertex-label (fst j) (f (fst j))) (edge-label m (λ j → f (fst j))) (f i)

  marked-corner : (s : L i) → color (inl (i , s)) ≡ inl s
  marked-corner s with discrete i i
  ... | no n = Empty.rec (n refl)
  ... | yes p = cong inl
    (cong (λ q → subst L q s) (Discrete→isSet discrete i i p refl) ∙ transportRefl s)
