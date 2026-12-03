{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseFirstTrack where

-- The original specified factorization path has trivial pointwise track
-- at each first vertex, uniformly in staircase length. This normalizes
-- the trailing correction of the right-hand top overlap.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vert
import HopfInvariantOne.Geometry.PushoutLeftTrack as Tr

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module V = Vert.Construction grid
  module S = V.S

  module Base (i j : ℕ) (x : typ (D i (suc j))) where
    track : (λ t → V.step-first zero i j t .fst x) ≡ refl
    track = Tr.Span.At.Rec.original-track _ _ x _ (S.step-cocone zero i j)

  module Successor (n i j : ℕ) (x : typ (D i (suc (suc (n + j))))) where
    module M = V.Next.M.M n i j (V.step n (suc i) j) (V.step-first n (suc i) j)
    track : (λ t → V.step-first (suc n) i j t .fst x) ≡ refl
    track = Tr.Span.At.Rec.original-track _ _ x _ M.cocone

    Y = cofib (V.step (suc n) i j .fst)
    q : typ (S.Stair (suc n) i j) → Y
    q = inr
    cone : Path Y (inl tt) (q (V.step (suc n) i j .fst (S.first (suc (suc n)) i j .fst x)))
    cone = push (S.first (suc (suc n)) i j .fst x)
    residual = cone ∙ cong q (λ t → V.step-first (suc n) i j t .fst x)
    simplifies : residual ≡ cone
    simplifies = cong (λ p → cone ∙ cong q p) track ∙ sym (rUnit cone)
