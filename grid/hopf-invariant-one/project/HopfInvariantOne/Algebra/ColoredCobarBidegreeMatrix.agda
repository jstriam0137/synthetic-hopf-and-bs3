{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarBidegreeMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarWeightedRowChart as Rows
import HopfInvariantOne.Algebra.ColoredCobarWeightedRowDifferential as RowD
import HopfInvariantOne.Algebra.ColoredCobarIndexedFaces as Faces
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Wt
import HopfInvariantOne.Algebra.ColoredCobarHomology as Cobar
import HopfInvariantOne.Algebra.FiniteCochainBiweight as Bi
import HopfInvariantOne.Algebra.FiniteCochainCoordinates as Coordinates
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Comparison.Homology as H

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module N where
    module N where
      module Bar where
        module E = Cobar.At.N.Bar.E A weight combine preserves V twice using (PositiveAssociative)
  module Window (assoc : N.N.Bar.E.PositiveAssociative) (m s t : ℕ) where
    module C = Wt.At A weight V t using (Rows; extend)
    private module X = Faces.At A ℕ combine V twice using (module S; face)
    matrix : ∀ k → C.Rows m k .fst → C.Rows m (suc k) .fst
    matrix k f p w = X.S.sumFin (suc (suc k)) (λ i → X.face i (C.extend (f (Ord.drop-vertex p i))) (w .fst))
    test : ℕ → Bool
    test j = j ≡ᵇ suc (suc s)
    module Nrm where
      open Cobar.At.Coalgebra A weight combine preserves V twice assoc m test (_≡ᵇ t) public using (equivalence)
      module T = Cobar.At.Coalgebra.T A weight combine preserves V twice assoc m test (_≡ᵇ t) using (complex)
      module HN = Cobar.At.Coalgebra.HN A weight combine preserves V twice assoc m test (_≡ᵇ t) using (Homology)
    module I = RowD.At A weight combine preserves V twice m s t (Bi.down test) (λ r → refl) using (row; formula)
    module M = RowD.At A weight combine preserves V twice m (suc s) t test (λ r → refl) using (row; formula)
    private module ReadM = Rows.At A weight combine preserves V twice m (suc s) t test (λ r → refl) using (on-word)
    module O = Rows.At A weight combine preserves V twice m (suc (suc s)) t (Bi.up test) (λ r → refl) using (row; on-word)
    private
      si : ∀ x → M.row .fst .fst (H.ShortComplex.incoming Nrm.T.complex .fst x) ≡ matrix s (I.row .fst .fst x)
      si x = funExt (λ p → funExt (λ w → ReadM.on-word (H.ShortComplex.incoming Nrm.T.complex .fst x) p w ∙ I.formula x p w))
      so : ∀ x → O.row .fst .fst (H.ShortComplex.outgoing Nrm.T.complex .fst x) ≡ matrix (suc s) (M.row .fst .fst x)
      so x = funExt (λ p → funExt (λ w → O.on-word (H.ShortComplex.outgoing Nrm.T.complex .fst x) p w ∙ M.formula x p w))
    module Transport = Coordinates.At Nrm.T.complex (C.Rows m s) (C.Rows m (suc s)) (C.Rows m (suc (suc s)))
      I.row M.row O.row (matrix s) (matrix (suc s)) si so using (complex; equivalence; module After)
    module Actual = Transport.After
    abstract
      normal-to-matrix : AbGroupEquiv Nrm.HN.Homology Actual.Homology
      normal-to-matrix = compGroupEquiv Nrm.equivalence Transport.equivalence
