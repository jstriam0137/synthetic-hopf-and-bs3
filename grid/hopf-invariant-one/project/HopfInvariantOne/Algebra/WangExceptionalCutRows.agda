{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangExceptionalCutRows where

-- The three exceptional columns of weight 4k−7, k ≥ 5, give an
-- identity minor of the edge-cut matrix. All six orders of each
-- source and every intermediate cut position are included.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Sigma using (_×_)
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I

data Column : Type₀ where first second third : Column

edges : ℕ → Column → R.Triple E.Arrow
edges r first = (0 , 3) , (1 , 4 + r) , (2 , 4 + r)
edges r second = (0 , 4 + r) , (1 , 3) , (2 , 4 + r)
edges r third = (0 , 4 + r) , (1 , 4 + r) , (2 , 3)

probe : Column → P.Four
probe first = (0 , 3) , (1 , 2) , (2 , 4) , (2 , 4)
probe second = (0 , 2) , (1 , 3) , (2 , 4) , (2 , 4)
probe third = (0 , 1) , (1 , 4) , (1 , 4) , (2 , 3)

diagonal : Column → Column → Bool
diagonal first first = true
diagonal second second = true
diagonal third third = true
diagonal _ _ = false

asList : {A : Type₀} → R.Triple A → List A
asList (x , y , z) = x ∷ y ∷ z ∷ []

private
  entry : Column → Column → R.Order → Bool
  entry q a o = P.parity (P.read (probe q)) (E.cuts (asList (R.order o (edges 0 a))))

  -- At this size the closed lists have at most six cuts. Checking
  -- them by reduction keeps enumeration independent of the Wang degree.
  finite : (q a : Column) (o : R.Order) → entry q a o ≡ diagonal q a
  finite first first R.abc = refl
  finite first first R.acb = refl
  finite first first R.bac = refl
  finite first first R.bca = refl
  finite first first R.cab = refl
  finite first first R.cba = refl
  finite first second R.abc = refl
  finite first second R.acb = refl
  finite first second R.bac = refl
  finite first second R.bca = refl
  finite first second R.cab = refl
  finite first second R.cba = refl
  finite first third R.abc = refl
  finite first third R.acb = refl
  finite first third R.bac = refl
  finite first third R.bca = refl
  finite first third R.cab = refl
  finite first third R.cba = refl
  finite second first R.abc = refl
  finite second first R.acb = refl
  finite second first R.bac = refl
  finite second first R.bca = refl
  finite second first R.cab = refl
  finite second first R.cba = refl
  finite second second R.abc = refl
  finite second second R.acb = refl
  finite second second R.bac = refl
  finite second second R.bca = refl
  finite second second R.cab = refl
  finite second second R.cba = refl
  finite second third R.abc = refl
  finite second third R.acb = refl
  finite second third R.bac = refl
  finite second third R.bca = refl
  finite second third R.cab = refl
  finite second third R.cba = refl
  finite third first R.abc = refl
  finite third first R.acb = refl
  finite third first R.bac = refl
  finite third first R.bca = refl
  finite third first R.cab = refl
  finite third first R.cba = refl
  finite third second R.abc = refl
  finite third second R.acb = refl
  finite third second R.bac = refl
  finite third second R.bca = refl
  finite third second R.cab = refl
  finite third second R.cba = refl
  finite third third R.abc = refl
  finite third third R.acb = refl
  finite third third R.bac = refl
  finite third third R.bca = refl
  finite third third R.cab = refl
  finite third third R.cba = refl

  data Vertex : Type₀ where v₀ v₁ v₂ v₃ hi : Vertex
  value : ℕ → Vertex → ℕ
  value r v₀ = 0
  value r v₁ = 1
  value r v₂ = 2
  value r v₃ = 3
  value r hi = 4 + r
  step : (r : ℕ) (v : Vertex) → I.raise 4 (value r v) ≡ value (suc r) v
  step r v₀ = refl
  step r v₁ = refl
  step r v₂ = refl
  step r v₃ = refl
  step r hi = refl
  vertex : (r : ℕ) (v : Vertex) → I.Gap.embed 4 r (value 0 v) ≡ value r v
  vertex zero v = refl
  vertex (suc r) v = cong (I.raise 4) (vertex r v) ∙ step r v
  arrow : (r : ℕ) (a b : Vertex) → E.Gap.embed 4 r (value 0 a , value 0 b) ≡ (value r a , value r b)
  arrow r a b = cong₂ _,_ (vertex r a) (vertex r b)
  lift-edges : (r : ℕ) (l : Column) → T.map₃ (E.Gap.embed 4 r) (edges 0 l) ≡ edges r l
  lift-edges r first i = arrow r v₀ v₃ i , arrow r v₁ hi i , arrow r v₂ hi i
  lift-edges r second i = arrow r v₀ hi i , arrow r v₁ v₃ i , arrow r v₂ hi i
  lift-edges r third i = arrow r v₀ hi i , arrow r v₁ hi i , arrow r v₂ v₃ i

module At (r : ℕ) where
  read = P.Pullback.apply (E.Gap.project 4 r)
  minor : (q a : Column) (o : R.Order) →
    P.parity (read (probe q)) (E.cuts (asList (R.order o (edges r a)))) ≡ diagonal q a
  minor q a o = cong (λ w → P.parity (read (probe q)) (E.cuts w)) (sym transported)
    ∙ P.Restrict.matrix 4 r (probe q) (asList (R.order o (edges 0 a))) ∙ finite q a o
    where
    transported : map (E.Gap.embed 4 r) (asList (R.order o (edges 0 a))) ≡ asList (R.order o (edges r a))
    transported = cong asList (T.map-order (E.Gap.embed 4 r) o (edges 0 a) ∙ cong (R.order o) (lift-edges r a))
