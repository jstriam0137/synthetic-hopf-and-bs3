{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MaySparseCoordinateBound where

-- Assemble the finite-coordinate kernel and quotient argument while
-- degree and filtration are variables. The later sparse instance
-- supplies concrete checked labels and the eleven measured rows.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.FinSet using (isFinSet; isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Discrete; ¬_)
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.SparseCycleUpperBound as K
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.ScalarBasisRead as R

module Construction (d p : ℕ) where
  private k = suc p
  module S = Tri.Construction d k 2
  module Q = E₂.InDegree.Page d k 1
  private
    abstract
      finite : isFinSet S.Index
      finite = S.finite
      disc : Discrete S.Index
      disc = isFinSet→Discrete finite
  module WithLabels (label : S.Index → T.Label) (injective : (i j : S.Index) → label i ≡ label j → i ≡ j)
    (absent : (i : S.Index) → ¬ (label i ≡ T.neighbours)) where
    module Reader (q : F.Probe) = R.Construction S.Index (λ i → F.match q (label i))
    private module Kernel = K.Construction S.Index disc finite label injective absent
    private module H = Kernel.In (E₂.InDegree.complex d k 1) S.equivalence
    Silent : Type₀
    Silent = (z : Q.Cycles .fst) (q : F.Probe) → Reader.read q .fst (invEq (S.equivalence .fst) (z .fst)) ≡ false
    module WithRows (rows : Silent) where
      private
        actual : (z : Q.Cycles .fst) → Kernel.K.Silent (H.coordinates .fst z)
        actual z q = rows z q
        module Result = H.Result actual
      open Result public using (unique-nonzero; outside)
