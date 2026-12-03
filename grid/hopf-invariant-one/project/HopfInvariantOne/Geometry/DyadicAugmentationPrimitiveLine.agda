{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DyadicAugmentationPrimitiveLine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; inj-m+)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤SumRight; suc-≤-suc; zero-<suc)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.StablePrimitiveWordExtension as W
import HopfInvariantOne.Geometry.StablePrimitiveWordDetection as Detect
import HopfInvariantOne.Geometry.TaggedReducedOperationWords as Words
import HopfInvariantOne.Geometry.DyadicProjectiveIndecomposables as Row
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Algebra.BinaryImageEquivalence as Binary
import HopfInvariantOne.Algebra.CubicFrobenius as Power
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Pos
import HopfInvariantOne.Algebra.MilnorFirstLinePower as First
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H

module At (j k : ℕ) (inside : Power.twoPower j < 2 + k) where
  n = 2 + k
  q = Power.twoPower j
  private
    module U = Row.At j (suc k) inside using (module U; raw; top; zero-prefix)
    module T = Words.At n using (K; composite; single)
    C = invGroupEquiv Bits.binary
    v = compGroupHom (Red.At.forget-hom T.K (n + q)) (compGroupHom (U.raw (n + q)) (GroupEquiv→GroupHom C))
    module V = W.Window.From k q inside v using (KillsWords; module Given)
    probe = R.read U.U.Space U.raw
    killed : V.KillsWords
    killed a i small p w = cong (C .fst .fst) (cong probe (T.composite (suc a) (suc i) w p)
      ∙ U.zero-prefix (suc i) (w .fst) zero-<suc (subst (suc (suc i) ≤_) sum (suc-≤-suc (≤SumRight {k = a}))))
      where
      sum : suc a + suc i ≡ q
      sum = inj-m+ {m = n} (+-assoc n (suc a) (suc i) ∙ p)
    module D = Detect.At k q (Pos.twoPower-positive j) inside using (Forms; read; module Compare)
  Forms = D.Forms
  form : Forms .fst
  form = V.Given.form killed
  private
    read-one : D.read .fst form ≡ C .fst .fst true
    read-one = cong (C .fst .fst) (cong probe (T.single q) ∙ U.top)
    faithful : isInjective D.read
    faithful x vanishes = D.Compare.faithful x (AbGroupStr.0g (Forms .snd)) (vanishes ∙ sym (IsGroupHom.pres1 (D.read .snd)))
    module E = Binary.At D.read faithful C form read-one using (equivalence)
  equivalence : AbGroupEquiv Forms (H.H.Homology j)
  equivalence = compGroupEquiv E.equivalence (compGroupEquiv Bits.binary (First.Construction.equivalence j))
  generator : equivalence .fst .fst form ≡ H.class j
  generator = cong (λ x → First.Construction.equivalence j .fst .fst (Bits.binary .fst .fst x)) read-one
    ∙ cong (First.Construction.equivalence j .fst .fst) (secEq (Bits.binary .fst) true) ∙ First.Construction.generator j
