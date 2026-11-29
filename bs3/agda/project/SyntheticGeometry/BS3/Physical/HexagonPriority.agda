{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.HexagonPriority where

-- Compare the intrinsic mixed-corner code to the retained priority
-- labeling before specializing its finite decision procedure.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.AxisColor as A
import SyntheticGeometry.BS3.Physical.HexagonSectorCriterion as H
import SyntheticGeometry.BS3.Physical.CapFlagCarriers as C
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels)

angular : {A D : Type} → Bool ⊎ A → Labels Bool A D
angular (inl b) = inl b
angular (inr a) = inr (inl a)

module Corners (I : Type) (L : I → Type) (i : I) (decide : Discrete I)
  (bit : S.Incidence.Vertex I L → Bool) (D : Type) where
  module Axis = A.Coloring I L decide i using (edge-label)
  module Hex = H.Coordinates I L i decide bit using (corner-color)
  color-read : (c : S.Incidence.Edge I L)
    → angular {D = D} (Hex.corner-color c) ≡ C.Priority (Axis.edge-label (c .fst) (c .snd)) (inr tt) (bit (inr (inl c)))
  color-read (m , u) with decide m i | decide i m
  ... | yes p | yes q = refl
  ... | yes p | no q = Empty.rec (q (sym p))
  ... | no p | yes q = Empty.rec (p (sym q))
  ... | no p | no q = cong (λ n → angular {D = D} (inr (u (i , n)))) (isProp¬ _ (λ r → p (sym r)) q)
