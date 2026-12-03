{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleJoinFace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot)
import HopfInvariantOne.Geometry.EMSquarefreeSlotContexts as Context
import HopfInvariantOne.Geometry.EMSquarefreeBarRows as Rows
import HopfInvariantOne.Geometry.EMSquarefreeSlotTable as Table
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as Coeff

module At (k D s : ℕ) where
  module H = Coeff.At k D
  module Fd = H.Fd
  module P = Rows.At Fd.n
  module X = P.In H.H.weights H.classes (H.data-at-weights .snd)
  module T = Table.At Fd.count
  module Geometry = X.Geometric s Scalars
  module Source = X.Paint (P.B.P.Loops s)
  module Target = X.Paint (P.B.P.Loops (suc s))
  Row = X.R.Row
  module R = Geometry.L
  source : Row s → Source.T.Class
  source ms = Source.value ms (P.B.decode s)
  target : Row (suc s) → Target.T.Class
  target ms = Target.value ms (P.B.decode (suc s))
  -- Tensor coordinates on the target determine every actual face on the
  -- source basis, with the same units and partial product as the cobar.
  coefficient : (ρ : R.Coordinates) (us : V.Vec (Slot T.T.A) (suc s))
    (reads : (vs : Row (suc s)) → R.read ρ (target vs) ≡ T.δ vs us) (i : F.Fin (suc (suc s))) (ms : Row s) →
    R.read ρ (Target.T.pull (P.B.P.face i) (source ms)) ≡ T.I.face i (T.δ ms) us
  coefficient ρ us reads i ms = Geometry.formula ρ i ms ∙ cong (X.R.sum i ms Scalars)
    (funExt λ t → reads (X.R.output i ms t)) ∙ T.coefficient i ms us
