{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseNumericalRows where

-- Compute the uniform matrix entry directly on the canonical ordered
-- representative of any numerical sparse count index.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
import HopfInvariantOne.Algebra.SparseTripleIndex as Id
import HopfInvariantOne.Algebra.SparseUniformCutProbes as U
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.ExteriorWordCounts as C

module Construction (r k : ℕ) where
  module I = Id.Construction r k
  private rank = I.d · I.d
  inspect : (i : I.Index) → E.Word
  inspect i = X.extract 3 (I.Box.expand 3 (C.Construction.representative rank 3 (i .fst , i .snd .fst) .fst))
  abstract
    entry : (q : F.Probe) (i : I.Index) →
      P.parity (U.Construction.read r (F.row q)) (E.cuts (inspect i)) ≡ F.match q (I.label i)
    entry q i = cong (λ z → P.parity (U.Construction.read r (F.row q)) (E.cuts (F.triple z))) (I.placement i)
      ∙ U.Construction.minor r q (I.label i) (I.order i)
