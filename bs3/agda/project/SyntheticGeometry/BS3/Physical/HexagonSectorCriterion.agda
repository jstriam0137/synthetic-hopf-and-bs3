{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.HexagonSectorCriterion where

-- Intrinsic finite colors for a marked hexagon. The normal bit is read
-- from the original signed flag vertex, so a chamber's three ranks lie
-- in its specified angular half without a separate equality decision.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt; tt*)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Coordinates (I : Type) (L : I → Type) (i : I) (decide : Discrete I)
  (normal-bit : S.Incidence.Vertex I L → Bool) where
  module Cells = S.Incidence I L using (Vertex; Edge; Face; edge-in-face)
  module Flag = F.Signed I L using (presentation; Triangles)
  corner-color : Cells.Edge → Bool ⊎ L i
  corner-color (m , u) with decide m i
  ... | yes p = inl (normal-bit (inr (inl (m , u))))
  ... | no n = inr (u (i , λ p → n (sym p)))
  side-color : Cells.Face → L i
  side-color f = f i

  incidence : (f : Cells.Face) (m : I)
    → Fan.Coordinates.incident (corner-color (m , Cells.edge-in-face f m)) (side-color f)
  incidence f m with decide m i
  ... | yes p = tt*
  ... | no n = refl

  face-bit : Flag.Triangles → Bool
  face-bit t = normal-bit (rank-vertex Flag.presentation t middle)
  private
    face-tag : Cells.Vertex → Bool
    face-tag (inl _) = false
    face-tag (inr (inl _)) = false
    face-tag (inr (inr _)) = true
  allows : (t : Flag.Triangles) (r : Rank) (u : Cells.Edge)
    → inr (inl u) ≡ rank-vertex Flag.presentation t r
    → Fan.Coordinates.member (face-bit t) (corner-color u)
  allows t r (m , u) h with decide m i
  ... | no n = tt
  ... | yes p = chosen t r (m , u) h
    where
    chosen : (t : Flag.Triangles) (r : Rank) (u : Cells.Edge)
      → inr (inl u) ≡ rank-vertex Flag.presentation t r
      → face-bit t ≡ normal-bit (inr (inl u))
    chosen t corner u h = Empty.rec (Sum.⊎Path.inl≢inr _ _ (sym h))
    chosen t middle u h = cong normal-bit (sym h)
    chosen t face u h = Empty.rec (false≢true (cong face-tag h))
