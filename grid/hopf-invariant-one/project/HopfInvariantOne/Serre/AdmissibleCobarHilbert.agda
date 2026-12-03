{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleCobarHilbert where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdmissibleExponentWindow as Exponent
import HopfInvariantOne.Algebra.CobarCountTotalDegree as Counts
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
open import HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights using (dot)
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin-cong)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Serre.BorelAdmissibleCoverage as Coverage
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Factors

-- Peeling off the top squares identifies old binary letters with all
-- strict admissible generators in the next Eilenberg–Mac Lane degree.
module Generators (n : ℕ) (positive : 0 < n) where
  private module T = W.At n positive using (word-equivalence; encoded-degree)
  letters : (W.Strict n × ℕ) ≃ W.Strict (suc n)
  letters = compEquiv T.word-equivalence (isoToEquiv (iso (Coverage.upper n)
    (Coverage.limited-word n) (λ _ → W.strict-ext refl) (λ _ → W.limited-ext refl)))
  shifted-degree : ∀ v a → suc n + W.degree (letters .fst (v , a) .fst)
    ≡ suc ((2 ^ a) · (n + W.degree (v .fst)))
  shifted-degree v a = cong suc (T.encoded-degree v a)

module At (k D : ℕ) where
  private module A = Factors.At k D using (n; count; index; offset; module S; module B)
  module C = Coverage.At k D using (variable-at; cost-at; distinct; covers)
  open A using (n; count)
  internal : F.Fin count → ℕ
  internal i = suc (A.offset i)
  weights : V.Vec ℕ count
  weights = VP.FinVec→Vec internal
  lookup-weight : ∀ i → V.lookup i weights ≡ internal i
  lookup-weight = funExt⁻ (VP.FinVec→Vec→FinVec internal)
  slot-degree : ∀ i j → internal (A.index .fst (i , j))
    ≡ twoPower (F.toℕ j) · A.B.C.cost (A.B.C.label i)
  slot-degree i j = cong (λ z → n + W.degree (A.S.word z .fst)) (retEq A.index (i , j))
    ∙ A.S.word-weight i j
  module P = Exponent.At (suc n) (suc D) zero-<suc count C.variable-at C.distinct C.covers
    using (weight; read; encode; on-count; module In)
  weight-equation : (a : E.Index count) → E.degree count a + dot weights a ≡ P.weight (Counts.read count a)
  weight-equation a = Counts.weighted weights a ∙ sumFin-cong count _ _ (λ i →
    cong (Counts.read count a i ·_) (cong suc (lookup-weight i) ∙ sym (C.cost-at i)))

  module In (d : ℕ) (bound : d ≤ suc D) where
    module H = Counts.At count weights d
    module M = P.In d bound using (Vectors; Mons; equivalence)
    private
      vectors : Iso H.Counts M.Vectors
      Iso.fun vectors (a , p) = Counts.read count a , sym (weight-equation a) ∙ p
      Iso.inv vectors (f , p) = Counts.write count f , weight-equation (Counts.write count f)
        ∙ cong P.weight (Iso.sec (Counts.counts count) f) ∙ p
      Iso.sec vectors (f , p) = Σ≡Prop (λ _ → isSetℕ _ _) (Iso.sec (Counts.counts count) f)
      Iso.ret vectors (a , p) = Σ≡Prop (λ _ → isSetℕ _ _) (Iso.ret (Counts.counts count) a)

    -- The disjoint union ranges over all r,t satisfying r+t=d; at every
    -- bidegree its source is exactly the count basis of cobar cohomology.
    equivalence : H.Bidegrees ≃ M.Mons
    equivalence = compEquiv (isoToEquiv H.total) (compEquiv (isoToEquiv vectors) M.equivalence)
    multiplicity : ∀ r t p a i → P.read (equivalence .fst (r , t , p , a) .fst) i
      ≡ Counts.read count (a .fst .fst) i
    multiplicity r t p a = P.on-count (Counts.read count (a .fst .fst))
