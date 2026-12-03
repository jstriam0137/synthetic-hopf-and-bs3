{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdMayIndex where

-- The numerical endpoint families injectively label the actual
-- count-vector basis in every positive-weight Wang third tridegree.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.FinData.Base as Fin
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.TripleEndpointCounts as Counts
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Families
import HopfInvariantOne.Algebra.WangMinimalMayWords as Words

module InDegree (d r p : ℕ) (eq : d ≡ Families.At.d r) where
  private
    module I = Tri.Construction d p 2
    module O = Ordered.Construction d p 2
    module B = W.Rectangle d d
    module C = Counts.Construction d
    module A = Families.At r
    n = d · d

  Index = I.Index
  private
    triple : {X Y : Type₀} → Σ X (λ _ → Σ X (λ _ → Σ X (λ _ → Y))) → R.Triple X
    triple (a , b , c , _) = a , b , c
    word : Index → R.Triple (Fin.Fin n)
    word i = triple (O.canonical i .fst)
    cells : Index → R.Triple W.Cell
    cells i = T.map₃ B.coordinates (word i)
    total : (w : R.Triple W.Cell) → R.total w ≡ S.sumWord 3 S.internalCost (Words.word w)
    total (x , y , z) = cong (λ a → S.internalCost x + (S.internalCost y + a)) (sym (N.+-zero _))
    degree : (i : Index) → R.total (cells i) ≡ A.d
    degree i = total (cells i) ∙ sym (S.At.internal d 3 (O.canonical i .fst)) ∙ O.canonical i .snd .fst ∙ eq
    result = λ (i : Index) → A.exhaustive (cells i) (degree i)
  order : Index → R.Order
  order i = result i .fst
  sorted : Index → R.Triple (Fin.Fin n)
  sorted i = R.order (order i) (word i)
  label : Index → Families.Family
  label i = result i .snd .fst
  permutation : Index → R.Order
  permutation i = result i .snd .snd .fst
  placement : (i : Index) → T.map₃ C.edge (sorted i) ≡ R.order (permutation i) (A.edges (label i))
  placement i = T.map-order C.edge (order i) (word i) ∙ sym (T.map-order T.endpoint (order i) (cells i))
    ∙ result i .snd .snd .snd

  private
    represented : (i : Index) → C.count (sorted i) ≡ i .fst
    represented i = C.same-count (sorted i) (word i) (order i) R.abc (T.map₃ C.edge (word i))
      (T.map-order C.edge (order i) (word i)) refl
      ∙ Count.Construction.representative n 3 (i .fst , i .snd .fst) .snd

  injective : (i j : Index) → label i ≡ label j → i ≡ j
  injective i j same = Σ≡Prop I.fits-is-prop (sym (represented i)
    ∙ C.same-count (sorted i) (sorted j) (permutation i) (permutation j) (A.edges (label j))
        (placement i ∙ cong (λ l → R.order (permutation i) (A.edges l)) same) (placement j)
    ∙ represented j)
