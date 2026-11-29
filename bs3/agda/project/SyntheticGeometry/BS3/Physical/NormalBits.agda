{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.NormalBits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; false; true; not; not≢const)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Coordinates (I : Type) (L : I → Type) (i : I) (decide : Discrete I)
  (sides : (Bool ⊎ L i) ≃ ((j : S.OtherAxis I i) → L (fst j))) where
  module Flag = F.Signed I L using (presentation; Triangles)
  Vertex = S.Incidence.Vertex I L
  Side : I → Type
  Side k = (j : S.OtherAxis I k) → L (fst j)
  read : Bool ⊎ L i → Bool
  read (inl b) = b
  read (inr _) = false
  normal-vertex : Bool → Vertex
  normal-vertex b = inr (inl (i , sides .fst (inl b)))
  normal-bit : Vertex → Bool
  normal-bit (inl _) = false
  normal-bit (inr (inr _)) = false
  normal-bit (inr (inl (k , w))) with decide k i
  ... | yes p = read (invEq sides (subst Side p w))
  ... | no _ = false

  read-normal : (b : Bool) → normal-bit (normal-vertex b) ≡ b
  read-normal b with decide i i
  ... | no n = Empty.rec (n refl)
  ... | yes p = cong (λ p → read (invEq sides (subst Side p (sides .fst (inl b)))))
      (Discrete→isSet decide i i p refl)
    ∙ cong (read ∘ invEq sides) (transportRefl (sides .fst (inl b)))
    ∙ cong read (retEq sides (inl b))

  face-bit : Flag.Triangles → Bool
  face-bit t = normal-bit (rank-vertex Flag.presentation t middle)
  private
    is-face : Vertex → Bool
    is-face (inl _) = false
    is-face (inr (inl _)) = false
    is-face (inr (inr _)) = true
  avoids-opposite : (t : Flag.Triangles) (r : Rank)
    → ¬ (rank-vertex Flag.presentation t r ≡ normal-vertex (not (face-bit t)))
  avoids-opposite t corner p = Sum.⊎Path.inl≢inr _ _ p
  avoids-opposite t middle p = not≢const (face-bit t)
    (sym (cong normal-bit p ∙ read-normal (not (face-bit t))))
  avoids-opposite t face p = not≢const false (cong is-face p)
