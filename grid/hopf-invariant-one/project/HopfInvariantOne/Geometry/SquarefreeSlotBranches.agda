{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SquarefreeSlotBranches where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (false; true)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask; emptyMask)
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C
import HopfInvariantOne.Geometry.EMSquarefreeExternalTerms as E

module Rows (l : ℕ) where
  Row = V.Vec (Mask l)
  Branch : {s : ℕ} → F.Fin (suc (suc s)) → Row s → Type₀
  Branch F.zero ms = Unit
  Branch {zero} (F.suc i) V.[] = Unit
  Branch {suc s} (F.suc F.zero) (m V.∷ ms) = C.Choice m
  Branch {suc s} (F.suc (F.suc i)) (m V.∷ ms) = Branch (F.suc i) ms
  output : {s : ℕ} (i : F.Fin (suc (suc s))) (ms : Row s) → Branch i ms → Row (suc s)
  output F.zero ms t = emptyMask l V.∷ ms
  output {zero} (F.suc i) V.[] t = emptyMask l V.∷ V.[]
  output {suc s} (F.suc F.zero) (m V.∷ ms) t = E.masks m t .fst V.∷ E.masks m t .snd V.∷ ms
  output {suc s} (F.suc (F.suc i)) (m V.∷ ms) t = m V.∷ output (F.suc i) ms t
  sum : {s : ℕ} (i : F.Fin (suc (suc s))) (ms : Row s) (Vg : AbGroup ℓ-zero) → (Branch i ms → Vg .fst) → Vg .fst
  sum F.zero ms Vg f = f tt
  sum {zero} (F.suc i) V.[] Vg f = f tt
  sum {suc s} (F.suc F.zero) (m V.∷ ms) Vg f = C.sum m Vg f
  sum {suc s} (F.suc (F.suc i)) (m V.∷ ms) Vg f = sum (F.suc i) ms Vg f

