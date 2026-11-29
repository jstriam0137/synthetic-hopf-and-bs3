{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalColor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapLabels as C
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.Consensus

-- A barycentric simplex is on a strict diagonal side exactly when all
-- its original corners choose that side.  Mixed simplices are equatorial.
module Coloring {ℓ : Level} (A : Type ℓ) (L : A → Type ℓ) (Side : Type ℓ)
  (finite : Counted A) (inhabited : PT.∥ A ∥₁)
  (finite-other : (m : A) → Counted (S.OtherAxis A m))
  (inhabited-other : (m : A) → PT.∥ S.OtherAxis A m ∥₁)
  (decide : Discrete Side) (side-of : (i : A) → L i → Side) where

  module D = F.Signed A L
  module Edge (m : A) (u : (j : S.OtherAxis A m) → L (fst j)) =
    Constant (finite-other m) (inhabited-other m) decide (λ j → side-of (fst j) (u j))
  module Face (f : (j : A) → L j) =
    Constant finite inhabited decide (λ j → side-of j (f j))

  color : S.Incidence.Vertex A L → C.cap_label Side
  color (inl (j , s)) = inl (side-of j s)
  color (inr (inl (m , u))) = Edge.value m u
  color (inr (inr f)) = Face.value f

  edge-face : (m : A) (f : (j : A) → L j)
    → C.compatible (Edge.value m (λ j → f (fst j))) (Face.value f)
  edge-face m f = PT.rec
    (compatible-prop (Discrete→isSet decide) (Edge.value m (λ j → f (fst j))) (Face.value f))
    (λ j → shared-label (Edge.value m (λ j → f (fst j))) (Face.value f)
      (side-of (fst j) (f (fst j)))
      (Edge.member m (λ j → f (fst j)) j) (Face.member f (fst j)))
    (inhabited-other m)

  edge-compatible : (e : D.Edges) → C.compatible (color (D.source e)) (color (D.target e))
  edge-compatible (inl ((m , u) , j)) = Edge.member m u j
  edge-compatible (inr (inl (f , m))) = edge-face m f
  edge-compatible (inr (inr (f , j))) = Face.member f j

  chamber-meets-cap : (t : D.Triangles)
    → C.meets_cap (color (D.source (P.Presentation.first D.presentation t)))
      (color (D.target (P.Presentation.first D.presentation t)))
      (color (D.target (P.Presentation.last D.presentation t)))
  chamber-meets-cap t = tt*

  marked-center : (k : (i : A) → L i ≃ Side)
    → ((i : A) (x : L i) → side-of i x ≡ fst (k i) x)
    → (s : Side) → color (inr (inr (λ i → invEq (k i) s))) ≡ inl s
  marked-center k same s = Face.all-value (λ i → invEq (k i) s) s
    (λ i → same i (invEq (k i) s) ∙ secEq (k i) s)
