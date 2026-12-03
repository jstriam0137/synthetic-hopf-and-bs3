{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicEndpointProbeCounts where

-- The five additive scores defining a restricted row probe can be
-- computed directly on the genuine finite May count vector. Applying
-- the probe there agrees with applying it to the expanded endpoint word.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Maybe.Base using (Maybe)
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Grade
import HopfInvariantOne.Algebra.ExteriorTensorBasis as V
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atom
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count

sum-extract : (n : ℕ) (f : E.Arrow → ℕ) (w : T.Word n) → S.sumWord n (λ c → f (X.endpoint c)) w ≡ P.sum f (X.extract n w)
sum-extract zero f tt = refl
sum-extract (suc n) f (c , w) = cong (f (X.endpoint c) +_) (sum-extract n f w)

module Construction (d : ℕ) (projection : E.Arrow → Maybe E.Arrow) where
  private r = d · d
  module Box = T.Rectangle d d
  module U = P.Pullback projection
  sums : (E.Arrow → ℕ) → V.Index r → ℕ
  sums f = Grade.sumCounts r (λ i → f (X.endpoint (Box.coordinates i)))
  sum-word : (n : ℕ) (f : E.Arrow → ℕ) (w : Atom.Construction.Word r n)
    → sums f (Count.Construction.count r n w) ≡ P.sum f (X.extract n (Box.expand n w))
  sum-word n f w = Grade.counts-word r n (λ i → f (X.endpoint (Box.coordinates i))) w
    ∙ S.At.cost-expand d n (λ c → f (X.endpoint c)) w ∙ sum-extract n f (Box.expand n w)
  value : P.Four → V.Index r → Bool
  value probe i = P.read-sums probe (sums U.bad i) (λ c → sums (U.good c) i)
  value-word : (n : ℕ) (probe : P.Four) (w : Atom.Construction.Word r n)
    → value probe (Count.Construction.count r n w) ≡ U.apply probe (X.extract n (Box.expand n w))
  value-word n probe w = cong₂ (P.read-sums probe) (sum-word n U.bad w) (funExt (λ c → sum-word n (U.good c) w))
