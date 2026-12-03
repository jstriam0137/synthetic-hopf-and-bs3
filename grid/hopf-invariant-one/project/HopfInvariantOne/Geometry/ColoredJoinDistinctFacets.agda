{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinDistinctFacets where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; znots; snotz)
import Cubical.Data.Empty as E
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Geometry.ColoredJoinParameterCells using (Label; old; vertex; extend)
open import HopfInvariantOne.Geometry.ColoredJoinParameterFaces using (selected)

private
  previous : ∀ {m s} → Label m s → Label (suc m) s → Label m s
  previous x (old y) = y
  previous x vertex = x
  previous x (extend y) = x
  remove-tip : ∀ {m s} → Label m s → Label (suc m) (suc s) → Label m s
  remove-tip x (old y) = x
  remove-tip x (extend y) = y
  mark : ∀ {m s} → Label (suc m) s → ℕ
  mark (old x) = zero
  mark vertex = 1
  mark (extend x) = 1

distinct : ∀ {m s} (v : Label m (suc s)) (i j : F.Fin (suc (suc s))) →
  selected v i .fst ≡ selected v j .fst → i ≡ j
distinct (old v) i j e = distinct v i j (cong (previous (selected v i .fst)) e)
distinct (extend v) F.zero F.zero e = refl
distinct {s = zero} (extend v) F.zero (F.suc F.zero) e = E.rec (znots (cong mark e))
distinct {s = zero} (extend v) (F.suc F.zero) F.zero e = E.rec (snotz (cong mark e))
distinct {s = zero} (extend v) (F.suc F.zero) (F.suc F.zero) e = refl
distinct {s = suc s} (extend v) F.zero (F.suc j) e = E.rec (znots (cong mark e))
distinct {s = suc s} (extend v) (F.suc i) F.zero e = E.rec (snotz (cong mark e))
distinct {s = suc s} (extend v) (F.suc i) (F.suc j) e =
  cong F.suc (distinct v i j (cong (remove-tip (selected v i .fst)) e))
