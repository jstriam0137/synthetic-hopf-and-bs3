{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenPrimitiveCobarComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤SumRight; suc-≤-suc; zero-<suc)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.List.Base as L
import Cubical.Data.Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.DegreeSixteenPrimitiveWordExtension as W
import HopfInvariantOne.Geometry.DegreeSixteenPrimitiveDetection as Detect
import HopfInvariantOne.Geometry.DegreeSixteenOperationPrimitives as P
import HopfInvariantOne.Geometry.TaggedReducedOperationWords as Words
import HopfInvariantOne.Algebra.BinaryImageEquivalence as Binary
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Algebra.MilnorFirstLinePower as First
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.WangBigradedOperations as O

private module U = Words.At.U 60 using (Space; generator)
module From (raw : R.Read U.Space) (one : R.read U.Space raw (U.generator (16 L.∷ L.[])) ≡ true)
  (zero-prefix : (a : ℕ) (w : L.List ℕ) → 0 < a → a < 16 → R.read U.Space raw (U.generator (a L.∷ w)) ≡ false) where
  private
    module T = Words.At 60 using (K; tag; composite; single)
    C = invGroupEquiv Bits.binary
    v = compGroupHom (Red.At.forget-hom T.K 76) (compGroupHom (raw 76) (GroupEquiv→GroupHom C))
    module V = W.From v using (KillsWords; module Given)
    probe = R.read U.Space raw
    killed : V.KillsWords
    killed j i small p w = cong (C .fst .fst) (cong probe (T.composite (suc j) (suc i) w p)
      ∙ zero-prefix (suc i) (w .fst) zero-<suc bound)
      where
      sum : suc j + suc i ≡ 16
      sum = inj-m+ {m = 60} p
      bound : suc i < 16
      bound = subst (suc (suc i) ≤_) sum (suc-≤-suc (≤SumRight {k = j}))

  primitive-form : P.Operations.Forms .fst
  primitive-form = V.Given.form killed
  private
    read-one : Detect.read .fst primitive-form ≡ C .fst .fst true
    read-one = cong (C .fst .fst) (cong probe (T.single 16) ∙ one)
    injective : isInjective Detect.read
    injective x killed = Detect.Compare.faithful x (AbGroupStr.0g (P.Operations.Forms .snd))
      (killed ∙ sym (IsGroupHom.pres1 (Detect.read .snd)))
    module G = Binary.At Detect.read injective C primitive-form read-one using (equivalence)
    to-cobar = compGroupEquiv G.equivalence (compGroupEquiv Bits.binary (First.Construction.equivalence 4))

  Continuation = P.Continuation
  presentation : PT.∥ Continuation ∥₁
  presentation = P.presentation
  module Actual (tail : Continuation) where
    module S = P.Actual tail using (module E; equivalence)
    E₂ = S.E.E.E₂
    equivalence : AbGroupEquiv E₂ (O.At.Source 0)
    equivalence = compGroupEquiv S.equivalence to-cobar
    h₄ : E₂ .fst
    h₄ = invEq (S.equivalence .fst) primitive-form
    generator : equivalence .fst .fst h₄ ≡ H.class 4
    generator = cong (to-cobar .fst .fst) (secEq (S.equivalence .fst) primitive-form)
      ∙ cong (λ x → First.Construction.equivalence 4 .fst .fst (Bits.binary .fst .fst x)) read-one
      ∙ cong (First.Construction.equivalence 4 .fst .fst) (secEq (Bits.binary .fst) true) ∙ First.Construction.generator 4
    nonzero : h₄ ≡ AbGroupStr.0g (E₂ .snd) → Cubical.Data.Empty.⊥
    nonzero e = H.class-nonzero 4 (sym generator ∙ cong (equivalence .fst .fst) e ∙ IsGroupHom.pres1 (equivalence .snd))
