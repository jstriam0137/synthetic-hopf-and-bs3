{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdOriginalOrder where

-- Recover the order of the original rectangle word from the two
-- permutations retained by its endpoint classification.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin)
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as O
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.WangThirdMayFamilies as F
import HopfInvariantOne.Algebra.WangThirdMayIndex as I
import HopfInvariantOne.Algebra.TripleEndpointCounts as Counts

private
  inverse : R.Order → R.Order
  inverse R.abc = R.abc
  inverse R.acb = R.acb
  inverse R.bac = R.bac
  inverse R.bca = R.cab
  inverse R.cab = R.bca
  inverse R.cba = R.cba
  undo : {X : Type₀} (o : R.Order) (x : R.Triple X) → R.order (inverse o) (R.order o x) ≡ x
  undo R.abc x = refl
  undo R.acb x = refl
  undo R.bac x = refl
  undo R.bca x = refl
  undo R.cab x = refl
  undo R.cba x = refl

  compose : {X : Type₀} (o t : R.Order) → Σ[ v ∈ R.Order ] ((x : R.Triple X) → R.order o (R.order t x) ≡ R.order v x)
  compose R.abc R.abc = R.abc , λ x → refl
  compose R.abc R.acb = R.acb , λ x → refl
  compose R.abc R.bac = R.bac , λ x → refl
  compose R.abc R.bca = R.bca , λ x → refl
  compose R.abc R.cab = R.cab , λ x → refl
  compose R.abc R.cba = R.cba , λ x → refl
  compose R.acb R.abc = R.acb , λ x → refl
  compose R.acb R.acb = R.abc , λ x → refl
  compose R.acb R.bac = R.bca , λ x → refl
  compose R.acb R.bca = R.bac , λ x → refl
  compose R.acb R.cab = R.cba , λ x → refl
  compose R.acb R.cba = R.cab , λ x → refl
  compose R.bac R.abc = R.bac , λ x → refl
  compose R.bac R.acb = R.cab , λ x → refl
  compose R.bac R.bac = R.abc , λ x → refl
  compose R.bac R.bca = R.cba , λ x → refl
  compose R.bac R.cab = R.acb , λ x → refl
  compose R.bac R.cba = R.bca , λ x → refl
  compose R.bca R.abc = R.bca , λ x → refl
  compose R.bca R.acb = R.cba , λ x → refl
  compose R.bca R.bac = R.acb , λ x → refl
  compose R.bca R.bca = R.cab , λ x → refl
  compose R.bca R.cab = R.abc , λ x → refl
  compose R.bca R.cba = R.bac , λ x → refl
  compose R.cab R.abc = R.cab , λ x → refl
  compose R.cab R.acb = R.bac , λ x → refl
  compose R.cab R.bac = R.cba , λ x → refl
  compose R.cab R.bca = R.abc , λ x → refl
  compose R.cab R.cab = R.bca , λ x → refl
  compose R.cab R.cba = R.acb , λ x → refl
  compose R.cba R.abc = R.cba , λ x → refl
  compose R.cba R.acb = R.bca , λ x → refl
  compose R.cba R.bac = R.cab , λ x → refl
  compose R.cba R.bca = R.acb , λ x → refl
  compose R.cba R.cab = R.bac , λ x → refl
  compose R.cba R.cba = R.abc , λ x → refl

module At (d r p : ℕ) (eq : d ≡ F.At.d r) where
  private
    module Id = I.InDegree d r p eq
    module M = O.Construction d p 2
    module C = Counts.Construction d
    module A = F.At r
  word : Id.Index → R.Triple (Fin (d · d))
  word i = let x = M.canonical i .fst in x .fst , x .snd .fst , x .snd .snd .fst
  ordered : (i : Id.Index) → Σ[ o ∈ R.Order ] T.map₃ C.edge (word i) ≡ R.order o (A.edges (Id.label i))
  ordered i = result .fst , sym (undo o (T.map₃ C.edge (word i))) ∙ cong (R.order (inverse o))
    (sym (T.map-order C.edge o (word i)) ∙ Id.placement i) ∙ result .snd (A.edges (Id.label i))
    where
    o = Id.order i
    result = compose {X = ℕ × ℕ} (inverse o) (Id.permutation i)
