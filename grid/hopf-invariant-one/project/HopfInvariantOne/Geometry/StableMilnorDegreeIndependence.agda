{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorDegreeIndependence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exponents
import HopfInvariantOne.Algebra.MilnorHeightMultiset as Multiset
import HopfInvariantOne.Geometry.StableProjectiveMilnorReaders as Readers
import HopfInvariantOne.Geometry.UniversalSteenrodMilnorComposition as Composition
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Matrix
import HopfInvariantOne.Geometry.ProjectiveMilnorCoproductPairing as Pair
import HopfInvariantOne.Geometry.TaggedExternalRead as R

private module A = CommRingStr (M.MilnorRing .snd)
private
  product : ∀ {n} (hs : V.Vec ℕ n) → Pair.monomial hs ≡ Multiset.product hs
  product V.[] = refl
  product (h V.∷ hs) = cong (M.Single.ξ h A.·_) (product hs)

module At (k l d : ℕ) (lower : d < suc k) (upper : d < suc l) where
  module K = Readers.InWindow k d lower using (label; multiplicity; module Milnor)
  module Lr = Readers.InWindow l d upper using (label; multiplicity)
  Index = K.Milnor.Exponents
  key₁ : Index → V.Vec ℕ (suc k)
  key₁ i = Matrix.At.key k (K.label (Iso.fun K.Milnor.iso i))
  key₂ : Index → V.Vec ℕ (suc l)
  key₂ i = Matrix.At.key l (Lr.label (Iso.fun K.Milnor.iso i))
  same-monomial : ∀ i → Pair.monomial (key₁ i) ≡ Pair.monomial (key₂ i)
  same-monomial i = product (key₁ i) ∙ Multiset.histogram (key₁ i) (key₂ i) (λ j → K.multiplicity i j ∙ sym (Lr.multiplicity i j)) ∙ sym (product (key₂ i))

  module Words (u v : L.List ℕ) where
    module Left = Composition.At.Words k u v using (raw; composite; degree-word; module Cut; module P; full-coproduct)
    module Right = Composition.At.Words l u v using (raw; composite; full-coproduct)
    stable : ∀ i → R.read (Composition.At.T.U.Space k) (Left.raw (key₁ i)) Left.composite
      ≡ R.read (Composition.At.T.U.Space l) (Right.raw (key₂ i)) Right.composite
    stable i = Left.full-coproduct (key₁ i) ∙ cong (λ m → Left.P.E.Vn.coeff Left.degree-word .fst (Left.Cut.Tensor.hom .fst (M.coproduct .fst m))) (same-monomial i)
      ∙ sym (Right.full-coproduct (key₂ i))
