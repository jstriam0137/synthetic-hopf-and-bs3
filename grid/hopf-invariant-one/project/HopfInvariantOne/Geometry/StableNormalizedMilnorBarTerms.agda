{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableNormalizedMilnorBarTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (true)
import Cubical.Data.List as L
import Cubical.Data.FinData.Base as F
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as Native
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar

slot : (slots : L.List Bar.Slot) → F.Fin (L.length slots) → Bar.Slot
slot (s L.∷ ss) F.zero = s
slot (s L.∷ ss) (F.suc i) = slot ss i

module Slice (ss : L.List Bar.Slot) = Native.At (L.length ss) (λ i → Bar.Slot.d (slot ss i))

tuple : (ss : L.List Bar.Slot) → Slice.Rows ss → Bar.Indices ss
tuple L.[] rows = tt
tuple (s L.∷ ss) rows = rows F.zero , tuple ss (λ j → rows (F.suc j))
rows : (ss : L.List Bar.Slot) → Bar.Indices ss → Slice.Rows ss
rows (s L.∷ ss) (x , xs) F.zero = x
rows (s L.∷ ss) (x , xs) (F.suc i) = rows ss xs i
private
  to-from : (ss : L.List Bar.Slot) (x : Bar.Indices ss) → tuple ss (rows ss x) ≡ x
  to-from L.[] tt = refl
  to-from (s L.∷ ss) (x , xs) = cong (x ,_) (to-from ss xs)
  from-to : (ss : L.List Bar.Slot) (x : Slice.Rows ss) → rows ss (tuple ss x) ≡ x
  from-to L.[] x = funExt λ ()
  from-to (s L.∷ ss) x = funExt λ { F.zero → refl ; (F.suc j) → funExt⁻ (from-to ss (λ i → x (F.suc i))) j }

module At (ss : L.List Bar.Slot) where
  module P = Slice ss
  module G = Bar.Multidegree ss
  private
    i = isoToEquiv (iso (tuple ss) (rows ss) (to-from ss) (from-to ss))
    module Change = Reindex.Reindex P.Rows (Bar.Indices ss) i Scalars
    chart = compGroupEquiv Change.equivalence G.basis
  -- A literal polynomial subgroup in the original cobar, embedded by
  -- P.include-normalized, is the dual of the actual tensor of stable operations.
  comparison : AbGroupEquiv P.B.Selected.Group (HomAbGroup (Bar.Bar ss) Scalars)
  comparison = compGroupEquiv (invGroupEquiv P.basis) chart
  evaluates : ∀ r xs → comparison .fst .fst (P.basis .fst .fst (P.Free.basis r .fst true)) .fst (Bar.pure ss xs)
    ≡ Bar.entry ss xs (tuple ss r)
  evaluates r xs = cong (λ z → chart .fst .fst z .fst (Bar.pure ss xs)) (retEq (P.basis .fst) (P.Free.basis r .fst true))
    ∙ G.on-pure (tuple ss r) xs
