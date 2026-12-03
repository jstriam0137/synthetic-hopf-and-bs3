{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseTripleIndex where

-- Actual numerical E₁ count indices of length three embed in the
-- thirteen sparse labels. The two columns missed by the row probes
-- have exact May weights seven (square) and three (neighbours).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.FinData.Base as F
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.ExteriorTensorBasis as V
import HopfInvariantOne.Algebra.ExteriorWordCounts as C
import HopfInvariantOne.Algebra.RectangularAtomicGrading as G
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.SparseThirdFourthExhaustion as X
import HopfInvariantOne.Algebra.TripleEndpointCounts as Counts

private
  asWord : (s : R.Triple W.Cell) → W.Word 3
  asWord (a , b , c) = a , b , c , tt
  number : (f : W.Cell → ℕ) (s : R.Triple W.Cell) → ℕ
  number f (a , b , c) = f a + (f b + f c)
  total-to-word : (f : W.Cell → ℕ) (s : R.Triple W.Cell) → number f s ≡ S.sumWord 3 f (asWord s)
  total-to-word f (a , b , c) = cong (λ x → f a + (f b + x)) (sym (N.+-zero (f c)))
  reorder : (o : R.Order) (a b c : ℕ) → let x , y , z = R.order o (a , b , c) in x + (y + z) ≡ a + (b + c)
  reorder R.abc a b c = refl
  reorder R.acb a b c = solveℕ!
  reorder R.bac a b c = solveℕ!
  reorder R.bca a b c = solveℕ!
  reorder R.cab a b c = solveℕ!
  reorder R.cba a b c = solveℕ!
  number-order : (f : W.Cell → ℕ) (o : R.Order) (s : R.Triple W.Cell) → number f (R.order o s) ≡ number f s
  number-order f o s = cong (λ v → v .fst + (v .snd .fst + v .snd .snd)) (T.map-order f o s)
    ∙ reorder o (f (s .fst)) (f (s .snd .fst)) (f (s .snd .snd))
  cell-injective : (a b : W.Cell) → T.endpoint a ≡ T.endpoint b → a ≡ b
  cell-injective (j , t) (k , s) e = cong₂ _,_ (N.injSuc (N.inj-+m {m = s} (cong (suc j +_) (sym (cong fst e)) ∙ cong snd e))) (cong fst e)
  triple-injective : (w z : R.Triple W.Cell) → T.map₃ T.endpoint w ≡ T.map₃ T.endpoint z → w ≡ z
  triple-injective (a , b , c) (x , y , z) h t = cell-injective a x (cong fst h) t ,
    cell-injective b y (cong (λ i → i .snd .fst) h) t , cell-injective c z (cong (λ i → i .snd .snd) h) t

-- Avoid exponential reduction of the symbolic degree while checking
-- the surrounding quotient groups. Its defining equation is public.
abstract
  sparseDegree : ℕ → ℕ
  sparseDegree r = X.Construction.internal r
  degree-equation : (r : ℕ) → sparseDegree r ≡ X.Construction.internal r
  degree-equation r = refl

module Construction (r k : ℕ) where
  module Bounds = X.Construction r
  d = sparseDegree r
  private rank = d · d
  module Box = W.Rectangle d d
  module Grade = G.Construction d d
  module Num = Counts.Construction d
  Fits : V.Index rank → Type₀
  Fits i = (V.degree rank i ≡ 3) × (G.sumCounts rank Grade.Graded.cost-index i ≡ d) × (G.sumCounts rank Grade.May.cost-index i ≡ k)
  Index = Σ[ i ∈ V.Index rank ] Fits i
  fits-prop : (i : V.Index rank) → isProp (Fits i)
  fits-prop i = isProp× (N.isSetℕ _ _) (isProp× (N.isSetℕ _ _) (N.isSetℕ _ _))
  word : Index → R.Triple (F.Fin rank)
  word i = w .fst , w .snd .fst , w .snd .snd .fst
    where w = C.Construction.representative rank 3 (i .fst , i .snd .fst) .fst
  global : Index → R.Triple W.Cell
  global i = T.map₃ Box.coordinates (word i)
  internal : (i : Index) → R.total (global i) ≡ d
  internal i = total-to-word S.internalCost (global i) ∙ sym (S.At.internal d 3 w)
    ∙ Grade.degree-count 3 (i .fst , i .snd .fst) ∙ i .snd .snd .fst
    where w = C.Construction.representative rank 3 (i .fst , i .snd .fst) .fst
  weight : (i : Index) → number S.mayCost (global i) ≡ k
  weight i = total-to-word S.mayCost (global i) ∙ sym (S.At.may d 3 w)
    ∙ Grade.weight-count 3 (i .fst , i .snd .fst) ∙ i .snd .snd .snd
    where w = C.Construction.representative rank 3 (i .fst , i .snd .fst) .fst

  classified : (i : Index) → T.Construction.Matches r (global i)
  classified i = T.Construction.exhaustive r (global i) (internal i ∙ degree-equation r)
  label : Index → T.Label
  label i = classified i .fst
  order : Index → R.Order
  order i = classified i .snd .fst
  placement : (i : Index) → T.map₃ Num.edge (word i) ≡ R.order (order i) (T.Construction.candidate r (label i))
  placement i = classified i .snd .snd

  injective : (i h : Index) → label i ≡ label h → i ≡ h
  injective i h same = Σ≡Prop fits-prop
    (sym (C.Construction.representative rank 3 (i .fst , i .snd .fst) .snd)
    ∙ Num.same-count (word i) (word h) (order i) (order h) (T.Construction.candidate r (label h))
        (placement i ∙ cong (λ l → R.order (order i) (T.Construction.candidate r l)) same) (placement h)
    ∙ C.Construction.representative rank 3 (h .fst , h .snd .fst) .snd)

  private
    source-weight : (i : Index) (s : R.Triple W.Cell) → T.Construction.candidate r (label i) ≡ T.map₃ T.endpoint s → k ≡ number S.mayCost s
    source-weight i s h = sym (weight i) ∙ cong (number S.mayCost) (triple-injective (global i) (R.order (order i) s)
      (placement i ∙ cong (R.order (order i)) h ∙ sym (T.map-order T.endpoint (order i) s)))
      ∙ number-order S.mayCost (order i) s
  square-weight : (i : Index) → label i ≡ T.square → k ≡ 7
  square-weight i h = source-weight i ((0 , 0) , (1 , 4 + r) , (1 , 4 + r)) (cong (T.Construction.candidate r) h)
  neighbour-weight : (i : Index) → label i ≡ T.neighbours → k ≡ 3
  neighbour-weight i h = source-weight i ((0 , 0) , (0 , 5 + r) , (0 , 6 + r)) (cong (T.Construction.candidate r) h)
