{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableCompositionAcrossDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec as V
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exponents
import HopfInvariantOne.Algebra.DirectSumSelection as Direct
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Algebra.ScalarBasisRead as Scalar
import HopfInvariantOne.Geometry.StableSteenrodMilnorTensor as Stable
import HopfInvariantOne.Geometry.StableMilnorDegreeIndependence as Shift
import HopfInvariantOne.Geometry.ProjectiveMilnorCoproductPairing as Represent

module At (d e : ℕ) where
  Labels = BasisWord e × BasisWord d
  module PairSum = Direct.Construction Labels (λ _ → Scalars) using (Total)
  Input = PairSum.Total
  Index = Exponents.InDegree.Exponents (d + e)
  module InDegree (k : ℕ) (small : d < suc k) (next : e < suc (k + d)) (total : d + e < suc k) where
    module T where
      open Stable.At k d e small next public using (slot-evaluation)
      module B where
        open Stable.At.B k d e small next public using (Result; composition; t)
        module U = Stable.At.B.U k d e small next using (Space)
        module O = Stable.At.B.O k d e small next using (equivalence)
        module I = Stable.At.B.I k d e small next using (equivalence)
      module Chart = Stable.At.Chart k d e small next using (Target; equivalence)
      module Monomial (hs : V.Vec ℕ (suc k)) = Stable.At.Monomial k d e small next hs using
        (projective; dual-coproduct; delta; actual)
    module K = Shift.At k k (d + e) total total using (key₁)
    from-words : Input .fst → T.Chart.Target .fst
    from-words z = z
    realizes : Input .fst → T.B.Result .fst
    realizes z = T.B.composition .fst (invEq (T.Chart.equivalence .fst) (from-words z))
    module Row (i : Index) where
      hs = K.key₁ i
      module M = T.Monomial hs using (projective; dual-coproduct; delta)
      observable : Input .fst → Bool
      observable z = M.projective T.B.t .fst (realizes z)
      evaluates : ∀ z → observable z ≡ Scalar.Construction.read Labels (T.slot-evaluation M.delta) .fst z
      evaluates z = cong (λ f → f .fst v) M.dual-coproduct ∙ cong (Scalar.Construction.read Labels (T.slot-evaluation M.delta) .fst)
        (secEq (T.Chart.equivalence .fst) (from-words z))
        where v = invEq (T.Chart.equivalence .fst) (from-words z)

  module Compare (k l : ℕ) (sk : d < suc k) (tk : e < suc (k + d)) (wk : d + e < suc k)
    (sl : d < suc l) (tl : e < suc (l + d)) (wl : d + e < suc l) where
    module K = InDegree k sk tk wk using (module Row; module T)
    module L = InDegree l sl tl wl using (module Row; module T)
    module S = Shift.At k l (d + e) wk wl using (same-monomial)
    same-coefficient : (i : Index) (z : Input .fst) → K.Row.observable i z ≡ L.Row.observable i z
    same-coefficient i z = K.Row.evaluates i z ∙ cong (λ p → Scalar.Construction.read Labels (K.T.slot-evaluation (Milnor.coproduct .fst p)) .fst z)
      (S.same-monomial i) ∙ sym (L.Row.evaluates i z)
