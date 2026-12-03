{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalLayerCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as Layers
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as S
import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment as A
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as N
import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary as Boundary
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (pair; boundary; into)

module At (B : Type₀) (b₀ : B) (m s : ℕ) (t : L.Label m (suc s)) where
  module X = Layers.At B b₀ m (suc s)
  module Row = S.Split (L.Label m (suc s)) (λ t → S.Disk.enter (X.Parameters t) (into (pair (suc s))))
  module Cell = Boundary.At B X.ps s (X.Parameters t) fst
    (λ z → N.native (b₀ ≡ z .fst) t (z .snd))
  e = S.Disk.enter (X.Parameters t) (into (pair (suc s)))
  module Extra = A.Extra e

  -- This strict form of the wedge inclusion is pointed by reflexivity.
  summand : cofib∙ (Cell.local-step .fst) →∙ X.Layer
  summand .fst x = X.normalized .fst .fst (Row.local t .fst (Iso.fun Extra.collapse x))
  summand .snd = refl

  private
    middle : typ (cofib∙ (Cell.local-step .fst)) → typ X.Layer
    middle (inl tt) = inl tt
    middle (inr (real z)) = Cell.cell-map .fst (inr (real z))
    middle (inr (extra tt)) = inr (extra tt)
    middle (push (real z) j) = Cell.cell-map .fst (push (real z) j)
    middle (push (extra tt) j) = push (extra tt) j

    extra-track : (x : _) → summand .fst x ≡ middle x
    extra-track (inl tt) = refl
    extra-track (inr (real z)) = refl
    extra-track (inr (extra tt)) = push (extra tt)
    extra-track (push (real z) i) = refl
    extra-track (push (extra tt) i) j = push (extra tt) (i ∧ j)

    prescribed : (x : _) → middle x ≡ Cell.cell-map .fst x
    prescribed (inl tt) = refl
    prescribed (inr (real z)) = refl
    prescribed (inr (extra tt)) = refl
    prescribed (push (real z) i) = refl
    prescribed (push (extra tt) i) j = rUnit (push (extra tt)) j i

  is-actual : summand ≡ Cell.cell-map
  is-actual = ΣPathP (funExt extra-track , refl) ∙ ΣPathP (funExt prescribed , refl)
