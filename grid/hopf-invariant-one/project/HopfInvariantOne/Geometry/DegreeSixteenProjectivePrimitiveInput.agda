{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenProjectivePrimitiveInput where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤SumRight; suc-≤-suc; zero-<suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List.Base as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.DegreeSixteenPrimitiveWordExtension as W
import HopfInvariantOne.Geometry.TaggedReducedOperationWords as Words
import HopfInvariantOne.Geometry.DegreeSixteenOperationReadType as E
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits

private module U = Words.At.U 60 using (Space; generator)
module From (raw : R.Read U.Space) (one : R.read U.Space raw (U.generator (16 L.∷ L.[])) ≡ true)
  (zero-prefix : (a : ℕ) (w : L.List ℕ) → 0 < a → a < 16 → R.read U.Space raw (U.generator (a L.∷ w)) ≡ false) where
  private
    module T = Words.At 60 using (K; composite; single)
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
  reading : E.Reading
  reading = V.Given.form killed , cong (C .fst .fst) (cong probe (T.single 16) ∙ one)
