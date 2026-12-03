{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdMayFamilies where

-- Unordered count-vector families for the Wang third May line. Each
-- shape includes the actual ordering of its three directed edges.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as Edge
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.DyadicTriples as Three
import HopfInvariantOne.Algebra.WangThirdEndpointTable as Ends

data Family : Type₀ where
  fork left right : ℕ → Family
  odd-square mixed₁ mixed₂ mixed₃ : Family

private
  three : {X : Type₀} {a b c x y z : X} → a ≡ x → b ≡ y → c ≡ z → (a , b , c) ≡ (x , y , z)
  three p q h i = p i , q i , h i

  permutation : (a b c x y z : ℕ) → Three.Permutation₃ a b c x y z
    → Σ[ o ∈ R.Order ] (a , b , c) ≡ R.order o (x , y , z)
  permutation a b c x y z (Three.first p (inl (q , s))) = R.abc , three p q s
  permutation a b c x y z (Three.first p (inr (q , s))) = R.acb , three p q s
  permutation a b c x y z (Three.middle p (inl (q , s))) = R.bac , three p q s
  permutation a b c x y z (Three.middle p (inr (q , s))) = R.bca , three p q s
  permutation a b c x y z (Three.last p (inl (q , s))) = R.cab , three p q s
  permutation a b c x y z (Three.last p (inr (q , s))) = R.cba , three p q s

module At (r : ℕ) where
  private module E = Ends.At r
  open E public using (d; k; prev)
  Pattern = R.Triple (ℕ × ℕ)
  edges : Family → Pattern
  edges (fork s) = (0 , 1) , (s , suc s) , (s , k)
  edges (left s) = (0 , 2) , (1 , s) , (s , k)
  edges (right s) = (0 , s) , (1 , 2) , (s , k)
  edges odd-square = (0 , 2) , (0 , prev) , (0 , prev)
  edges mixed₁ = (0 , 3) , (1 , prev) , (2 , prev)
  edges mixed₂ = (0 , prev) , (1 , 3) , (2 , prev)
  edges mixed₃ = (0 , prev) , (1 , prev) , (2 , 3)
  Matches : R.Triple Edge.Cell → Type₀
  Matches w = Σ[ f ∈ Family ] Σ[ o ∈ R.Order ] T.map₃ T.endpoint w ≡ R.order o (edges f)

  private
    match : (x y z : Edge.Cell) → E.Shape x y z → Matches (x , y , z)
    match x y z (E.all-odd sx sy sz result) = choose result
      where
      at-zero : {a b c : ℕ} → Three.Permutation₃ (Edge.end x) (Edge.end y) (Edge.end z) a b c
        → Σ[ o ∈ R.Order ] T.map₃ T.endpoint (x , y , z) ≡ R.order o ((0 , a) , (0 , b) , (0 , c))
      at-zero {a} {b} {c} row = o , three (cong (_, Edge.end x) sx) (cong (_, Edge.end y) sy) (cong (_, Edge.end z) sz)
        ∙ cong (T.map₃ (0 ,_)) path ∙ T.map-order (0 ,_) o (a , b , c)
        where
        perm = permutation (Edge.end x) (Edge.end y) (Edge.end z) a b c row
        o = perm .fst
        path = perm .snd
      choose : Three.Permutation₃ (Edge.end x) (Edge.end y) (Edge.end z) 1 1 k
        ⊎ Three.Permutation₃ (Edge.end x) (Edge.end y) (Edge.end z) 2 prev prev → Matches (x , y , z)
      choose (inl row) = fork 0 , at-zero row
      choose (inr row) = odd-square , at-zero row
    match x y z (E.short x0 same (inl (yk , zend))) = fork (Edge.start y) , R.acb ,
      three (cong T.endpoint x0) (cong (Edge.start y ,_) yk) (cong₂ _,_ (sym same) zend)
    match x y z (E.short x0 same (inr (yend , zk))) = fork (Edge.start y) , R.abc ,
      three (cong T.endpoint x0) (cong (Edge.start y ,_) yend) (cong₂ _,_ (sym same) zk)
    match x y z (E.mixed-row sx sy (E.ordinary (inl (ex , ey , ez)))) = left (Edge.start z) , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong (Edge.start z ,_) ez)
    match x y z (E.mixed-row sx sy (E.ordinary (inr (ex , ey , ez)))) = right (Edge.start z) , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong (Edge.start z ,_) ez)
    match x y z (E.mixed-row sx sy (E.special sz (Three.first ex (inl (ey , ez))))) = mixed₁ , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)
    match x y z (E.mixed-row sx sy (E.special sz (Three.first ex (inr (ey , ez))))) = mixed₁ , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)
    match x y z (E.mixed-row sx sy (E.special sz (Three.middle ex (inl (ey , ez))))) = mixed₂ , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)
    match x y z (E.mixed-row sx sy (E.special sz (Three.middle ex (inr (ey , ez))))) = mixed₃ , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)
    match x y z (E.mixed-row sx sy (E.special sz (Three.last ex (inl (ey , ez))))) = mixed₂ , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)
    match x y z (E.mixed-row sx sy (E.special sz (Three.last ex (inr (ey , ez))))) = mixed₃ , R.abc ,
      three (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)

  exhaustive : (w : R.Triple Edge.Cell) → R.total w ≡ d
    → Σ[ o ∈ R.Order ] Matches (R.order o w)
  exhaustive w eq = o , match (v .fst) (v .snd .fst) (v .snd .snd) (result .snd)
    where
    result = E.exhaustive w eq
    o = result .fst
    v = R.order o w
