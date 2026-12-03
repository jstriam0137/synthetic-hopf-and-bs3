{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TripleEndpointCounts where

-- Three-edge count vectors are equal if their endpoint triples agree
-- up to permutation. Proof uses the actual word-count increment and
-- the injective rectangular edge coordinates, not coefficient axioms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.ExteriorTensorBasis as V
import HopfInvariantOne.Algebra.ExteriorWordCounts as C
import HopfInvariantOne.Algebra.SquarefreeRectangles as Rect
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T

private
  comm : (n : ℕ) (i j : F.Fin n) (a : V.Index n)
    → C.increment n i (C.increment n j a) ≡ C.increment n j (C.increment n i a)
  comm (suc n) F.zero F.zero a = refl
  comm (suc n) F.zero (F.suc j) a = refl
  comm (suc n) (F.suc i) F.zero a = refl
  comm (suc n) (F.suc i) (F.suc j) (k , a) = cong (k ,_) (comm n i j a)
  un : R.Order → R.Order
  un R.abc = R.abc
  un R.acb = R.acb
  un R.bac = R.bac
  un R.bca = R.cab
  un R.cab = R.bca
  un R.cba = R.cba
  undo : {A : Type₀} (o : R.Order) (w : R.Triple A) → R.order (un o) (R.order o w) ≡ w
  undo R.abc w = refl
  undo R.acb w = refl
  undo R.bac w = refl
  undo R.bca w = refl
  undo R.cab w = refl
  undo R.cba w = refl
  edge-inj : (a b : W.Cell) → T.endpoint a ≡ T.endpoint b → a ≡ b
  edge-inj (j , t) (k , s) h = cong₂ _,_ (N.injSuc (N.inj-+m {m = s} (cong (suc j +_) (sym (cong fst h)) ∙ cong snd h))) (cong fst h)

module Construction (d : ℕ) where
  private r = d · d
  module Box = W.Rectangle d d
  module Q = Rect.Rectangle d d
  edge : F.Fin r → ℕ × ℕ
  edge i = T.endpoint (Box.coordinates i)
  private
    coord-inj : (i j : F.Fin r) → Box.coordinates i ≡ Box.coordinates j → i ≡ j
    coord-inj i j h = sym (secEq Q.indices i) ∙ cong (Q.indices .fst) (cong₂ _,_ (FP.inj-toℕ (cong fst h)) (FP.inj-toℕ (cong snd h))) ∙ secEq Q.indices j
  edge-unique : (i j : F.Fin r) → edge i ≡ edge j → i ≡ j
  edge-unique i j h = coord-inj i j (edge-inj (Box.coordinates i) (Box.coordinates j) h)
  count : R.Triple (F.Fin r) → V.Index r
  count (a , b , c) = C.Construction.count r 3 (a , b , c , tt)
  private
    base = C.Construction.count r 0 tt
    inc = C.increment r
    inv-order : (o : R.Order) (w : R.Triple (F.Fin r)) → count (R.order o w) ≡ count w
    inv-order R.abc w = refl
    inv-order R.acb (a , b , c) = cong (inc a) (comm r c b base)
    inv-order R.bac (a , b , c) = comm r b a (inc c base)
    inv-order R.bca (a , b , c) = cong (inc b) (comm r c a base) ∙ comm r b a (inc c base)
    inv-order R.cab (a , b , c) = comm r c a (inc b base) ∙ cong (inc a) (comm r c b base)
    inv-order R.cba (a , b , c) = comm r c b (inc a base) ∙ cong (inc b) (comm r c a base) ∙ comm r b a (inc c base)
    three-inj : (w v : R.Triple (F.Fin r)) → T.map₃ edge w ≡ T.map₃ edge v → w ≡ v
    three-inj (a , b , c) (i , j , k) h t = edge-unique a i (cong fst h) t ,
      edge-unique b j (cong (λ s → s .snd .fst) h) t , edge-unique c k (cong (λ s → s .snd .snd) h) t
    restore : (w : R.Triple (F.Fin r)) (o : R.Order) (s : R.Triple (ℕ × ℕ)) → T.map₃ edge w ≡ R.order o s
      → T.map₃ edge (R.order (un o) w) ≡ s
    restore w o s h = T.map-order edge (un o) w ∙ cong (R.order (un o)) h ∙ undo o s

  same-count : (w v : R.Triple (F.Fin r)) (a b : R.Order) (s : R.Triple (ℕ × ℕ))
    → T.map₃ edge w ≡ R.order a s → T.map₃ edge v ≡ R.order b s → count w ≡ count v
  same-count w v a b s h g = sym (inv-order (un a) w)
    ∙ cong count (three-inj (R.order (un a) w) (R.order (un b) v) (restore w a s h ∙ sym (restore v b s g)))
    ∙ inv-order (un b) v
