{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangMiddleFiniteCuts where

-- These small cut calculations provide the coupled rows of the shared
-- May weight. The triples are the named fork, left path and right path.
-- Finite base alphabets are deliberately independent of the Adams cutoff.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.WangExceptionalCutRows as W

data Kind : Type₀ where A B₂ B₃ C₃ B₄ C₄ : Kind

fork : ℕ → R.Triple E.Arrow
fork k = (0 , 1) , (1 , 2) , (1 , k)
left : ℕ → ℕ → R.Triple E.Arrow
left s k = (0 , 2) , (1 , s) , (s , k)
right : ℕ → ℕ → R.Triple E.Arrow
right s k = (0 , s) , (1 , 2) , (s , k)
col : ℕ → Kind → R.Triple E.Arrow
col k A = fork k
col k B₂ = left 2 k
col k B₃ = left 3 k
col k C₃ = right 3 k
col k B₄ = left 4 k
col k C₄ = right 4 k
read : P.Four → ℕ → Kind → R.Order → Bool
read q k c o = P.parity (P.read q) (E.cuts (W.asList (R.order o (col k c))))

row₂ : P.Four
row₂ = (0 , 1) , (1 , 2) , (1 , 2) , (2 , 3)
row₃ : P.Four
row₃ = (0 , 1) , (1 , 2) , (1 , 3) , (3 , 4)
row₃₄ : P.Four
row₃₄ = (0 , 2) , (1 , 3) , (3 , 4) , (4 , 5)

-- P₂ reads a+u. P₃ reads a+b₃+c₃. Q₃₄ reads b₃+b₄.
row₂-A : (o : R.Order) → read row₂ 3 A o ≡ true
row₂-A R.abc = refl
row₂-A R.acb = refl
row₂-A R.bac = refl
row₂-A R.bca = refl
row₂-A R.cab = refl
row₂-A R.cba = refl

row₂-B₂ : (o : R.Order) → read row₂ 3 B₂ o ≡ true
row₂-B₂ R.abc = refl
row₂-B₂ R.acb = refl
row₂-B₂ R.bac = refl
row₂-B₂ R.bca = refl
row₂-B₂ R.cab = refl
row₂-B₂ R.cba = refl

row₃-A : (o : R.Order) → read row₃ 4 A o ≡ true
row₃-A R.abc = refl
row₃-A R.acb = refl
row₃-A R.bac = refl
row₃-A R.bca = refl
row₃-A R.cab = refl
row₃-A R.cba = refl

row₃-B₂ : (o : R.Order) → read row₃ 4 B₂ o ≡ false
row₃-B₂ R.abc = refl
row₃-B₂ R.acb = refl
row₃-B₂ R.bac = refl
row₃-B₂ R.bca = refl
row₃-B₂ R.cab = refl
row₃-B₂ R.cba = refl

row₃-B₃ : (o : R.Order) → read row₃ 4 B₃ o ≡ true
row₃-B₃ R.abc = refl
row₃-B₃ R.acb = refl
row₃-B₃ R.bac = refl
row₃-B₃ R.bca = refl
row₃-B₃ R.cab = refl
row₃-B₃ R.cba = refl

row₃-C₃ : (o : R.Order) → read row₃ 4 C₃ o ≡ true
row₃-C₃ R.abc = refl
row₃-C₃ R.acb = refl
row₃-C₃ R.bac = refl
row₃-C₃ R.bca = refl
row₃-C₃ R.cab = refl
row₃-C₃ R.cba = refl

row₃₄-A : (o : R.Order) → read row₃₄ 5 A o ≡ false
row₃₄-A R.abc = refl
row₃₄-A R.acb = refl
row₃₄-A R.bac = refl
row₃₄-A R.bca = refl
row₃₄-A R.cab = refl
row₃₄-A R.cba = refl

row₃₄-B₂ : (o : R.Order) → read row₃₄ 5 B₂ o ≡ false
row₃₄-B₂ R.abc = refl
row₃₄-B₂ R.acb = refl
row₃₄-B₂ R.bac = refl
row₃₄-B₂ R.bca = refl
row₃₄-B₂ R.cab = refl
row₃₄-B₂ R.cba = refl

row₃₄-B₃ : (o : R.Order) → read row₃₄ 5 B₃ o ≡ true
row₃₄-B₃ R.abc = refl
row₃₄-B₃ R.acb = refl
row₃₄-B₃ R.bac = refl
row₃₄-B₃ R.bca = refl
row₃₄-B₃ R.cab = refl
row₃₄-B₃ R.cba = refl

row₃₄-C₃ : (o : R.Order) → read row₃₄ 5 C₃ o ≡ false
row₃₄-C₃ R.abc = refl
row₃₄-C₃ R.acb = refl
row₃₄-C₃ R.bac = refl
row₃₄-C₃ R.bca = refl
row₃₄-C₃ R.cab = refl
row₃₄-C₃ R.cba = refl

row₃₄-B₄ : (o : R.Order) → read row₃₄ 5 B₄ o ≡ true
row₃₄-B₄ R.abc = refl
row₃₄-B₄ R.acb = refl
row₃₄-B₄ R.bac = refl
row₃₄-B₄ R.bca = refl
row₃₄-B₄ R.cab = refl
row₃₄-B₄ R.cba = refl

row₃₄-C₄ : (o : R.Order) → read row₃₄ 5 C₄ o ≡ false
row₃₄-C₄ R.abc = refl
row₃₄-C₄ R.acb = refl
row₃₄-C₄ R.bac = refl
row₃₄-C₄ R.bca = refl
row₃₄-C₄ R.cab = refl
row₃₄-C₄ R.cba = refl

-- The two incoming columns are separated by the B₃ and C₃ coordinates.
incoming-left incoming-right : E.Word
incoming-left = (0 , 2) ∷ (1 , 4) ∷ []
incoming-right = (0 , 4) ∷ (1 , 2) ∷ []
probe-B probe-C : P.Four
probe-B = (0 , 2) , (1 , 3) , (3 , 4) , (0 , 2)
probe-C = (0 , 3) , (1 , 2) , (3 , 4) , (0 , 3)

incoming-B-left : P.parity (P.read probe-B) (E.cuts incoming-left) ≡ true
incoming-B-left = refl
incoming-B-right : P.parity (P.read probe-B) (E.cuts incoming-right) ≡ false
incoming-B-right = refl
incoming-C-left : P.parity (P.read probe-C) (E.cuts incoming-left) ≡ false
incoming-C-left = refl
incoming-C-right : P.parity (P.read probe-C) (E.cuts incoming-right) ≡ true
incoming-C-right = refl
