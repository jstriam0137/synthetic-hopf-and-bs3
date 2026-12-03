{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayEndpointBoundaryProbes where

-- For every actual E₁ basis element, apply the genuine d₁ and then
-- the linear probe: the result is the XOR of the row probe on all
-- strict endpoint cuts, with the checked list multiplicities.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; _⊕_)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as O
import HopfInvariantOne.Algebra.MayFirstDifferentialBasis as Matrix
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.AtomicEdgeGradings as Grade
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as C
import HopfInvariantOne.Algebra.AtomicCutFamilies as Target
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.CheckedWordSums as Sums
import HopfInvariantOne.Algebra.MayEndpointProbeReads as Reads

private
  mapped-parity : {A B : Type₀} (f : B → Bool) (g : A → B) (xs : List A)
    → C.total AC.Scalars (λ a → f (g a)) xs ≡ P.parity f (map g xs)
  mapped-parity f g [] = refl
  mapped-parity f g (a ∷ xs) = cong (f (g a) ⊕_) (mapped-parity f g xs)

module Construction (d p n : ℕ) (projection : E.Arrow → Maybe E.Arrow) (probe : P.Four) where
  private
    k = suc p
    u = suc n
    v = suc u
    module S = O.Construction d k n
    module Tgt = O.Construction d p u
    module R = Reads.Construction d p u projection probe
    module Box = T.Rectangle d d
    test = P.Pullback.apply projection probe
    page = May.InDegree.Associated.FirstPagePositive d k u
    d₁ = D.InDegree.d₁ d k n
    calculate = Matrix.Construction.d₁-ordered d p n
    terms = Matrix.Construction.terms d p n
  abstract
    on-column : (c : S.Checked) → R.read .fst (d₁ .fst (S.class c)) ≡ P.parity test (E.cuts (X.extract u (Box.expand u (c .fst))))
    on-column c = cong (R.read .fst) (calculate c)
      ∙ Sums.hom-total page AC.Scalars R.read Tgt.class (terms c)
      ∙ sym (Sums.Checked.sum-matching (Grade.Grade u word) A.target AC.Scalars
          (λ z → test (X.extract v z)) (λ z → R.read .fst (Tgt.class z))
          (λ z g → sym (R.on-ordered (A.target z g) ∙ cong (λ w → test (X.extract v w)) (A.expands z g)))
          (Grade.cut-grades u word))
      ∙ mapped-parity test (X.extract v) (C.cuts u word)
      ∙ cong (P.parity test) (X.theorem u word)
      where
      module A = Target.InDegree.From d k u c
      word : T.Word u
      word = Box.expand u (c .fst)
