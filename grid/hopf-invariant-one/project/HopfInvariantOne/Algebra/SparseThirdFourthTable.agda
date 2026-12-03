{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseThirdFourthTable where

-- Every actual word of length three in degree 3·2^j+1 (j≥5)
-- has one of these thirteen unordered endpoint lists. Coordinates
-- are oriented (start,end), and the finite permutation is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthExhaustion as X
import HopfInvariantOne.Algebra.SparseTripleEndpointTable as A
import HopfInvariantOne.Algebra.SparsePairValuations as Pair
import HopfInvariantOne.Algebra.DyadicTriples as D
open import HopfInvariantOne.Algebra.BinaryEdgeEndpoints using (Cell; start; end; advances)

data Vertex : Type₀ where
  v0 v1 v2 v3 v4 prev power after next : Vertex
Arrow = Vertex × Vertex

data Label : Type₀ where
  square neighbours odds l₁ l₂ l₃ l₄ l₅ l₆ m₁ m₂ t₁ t₂ : Label

edges : Label → R.Triple Arrow
edges square = (v0 , v1) , (prev , after) , (prev , after)
edges neighbours = (v0 , v1) , (power , after) , (after , next)
edges odds = (v0 , v2) , (v0 , power) , (v0 , after)
edges l₁ = (v0 , v3) , (v1 , power) , (v2 , after)
edges l₂ = (v0 , v3) , (v1 , after) , (v2 , power)
edges l₃ = (v0 , power) , (v1 , v3) , (v2 , after)
edges l₄ = (v0 , power) , (v1 , after) , (v2 , v3)
edges l₅ = (v0 , after) , (v1 , v3) , (v2 , power)
edges l₆ = (v0 , after) , (v1 , power) , (v2 , v3)
edges m₁ = (v0 , v2) , (v1 , after) , (power , after)
edges m₂ = (v0 , after) , (v1 , v2) , (power , after)
edges t₁ = (v0 , v2) , (v1 , power) , (after , next)
edges t₂ = (v0 , power) , (v1 , v2) , (after , next)

map₃ : {B C : Type₀} → (B → C) → R.Triple B → R.Triple C
map₃ f (a , b , c) = f a , f b , f c
endpoint : Cell → ℕ × ℕ
endpoint c = start c , end c
map-order : {B C : Type₀} (f : B → C) (o : R.Order) (w : R.Triple B) → map₃ f (R.order o w) ≡ R.order o (map₃ f w)
map-order f R.abc w = refl
map-order f R.acb w = refl
map-order f R.bac w = refl
map-order f R.bca w = refl
map-order f R.cab w = refl
map-order f R.cba w = refl

private
  compose : R.Order → R.Order → R.Order
  compose R.abc R.abc = R.abc
  compose R.abc R.acb = R.acb
  compose R.abc R.bac = R.bac
  compose R.abc R.bca = R.bca
  compose R.abc R.cab = R.cab
  compose R.abc R.cba = R.cba
  compose R.acb R.abc = R.acb
  compose R.acb R.acb = R.abc
  compose R.acb R.bac = R.bca
  compose R.acb R.bca = R.bac
  compose R.acb R.cab = R.cba
  compose R.acb R.cba = R.cab
  compose R.bac R.abc = R.bac
  compose R.bac R.acb = R.cab
  compose R.bac R.bac = R.abc
  compose R.bac R.bca = R.cba
  compose R.bac R.cab = R.acb
  compose R.bac R.cba = R.bca
  compose R.bca R.abc = R.bca
  compose R.bca R.acb = R.cba
  compose R.bca R.bac = R.acb
  compose R.bca R.bca = R.cab
  compose R.bca R.cab = R.abc
  compose R.bca R.cba = R.bac
  compose R.cab R.abc = R.cab
  compose R.cab R.acb = R.bac
  compose R.cab R.bac = R.cba
  compose R.cab R.bca = R.abc
  compose R.cab R.cab = R.bca
  compose R.cab R.cba = R.acb
  compose R.cba R.abc = R.cba
  compose R.cba R.acb = R.bca
  compose R.cba R.bac = R.cab
  compose R.cba R.bca = R.acb
  compose R.cba R.cab = R.bac
  compose R.cba R.cba = R.abc
  composition : {B : Type₀} (o t : R.Order) (w : R.Triple B) → R.order o (R.order t w) ≡ R.order (compose o t) w
  composition R.abc R.abc w = refl
  composition R.abc R.acb w = refl
  composition R.abc R.bac w = refl
  composition R.abc R.bca w = refl
  composition R.abc R.cab w = refl
  composition R.abc R.cba w = refl
  composition R.acb R.abc w = refl
  composition R.acb R.acb w = refl
  composition R.acb R.bac w = refl
  composition R.acb R.bca w = refl
  composition R.acb R.cab w = refl
  composition R.acb R.cba w = refl
  composition R.bac R.abc w = refl
  composition R.bac R.acb w = refl
  composition R.bac R.bac w = refl
  composition R.bac R.bca w = refl
  composition R.bac R.cab w = refl
  composition R.bac R.cba w = refl
  composition R.bca R.abc w = refl
  composition R.bca R.acb w = refl
  composition R.bca R.bac w = refl
  composition R.bca R.bca w = refl
  composition R.bca R.cab w = refl
  composition R.bca R.cba w = refl
  composition R.cab R.abc w = refl
  composition R.cab R.acb w = refl
  composition R.cab R.bac w = refl
  composition R.cab R.bca w = refl
  composition R.cab R.cab w = refl
  composition R.cab R.cba w = refl
  composition R.cba R.abc w = refl
  composition R.cba R.acb w = refl
  composition R.cba R.bac w = refl
  composition R.cba R.bca w = refl
  composition R.cba R.cab w = refl
  composition R.cba R.cba w = refl
  inverse : R.Order → R.Order
  inverse R.abc = R.abc
  inverse R.acb = R.acb
  inverse R.bac = R.bac
  inverse R.bca = R.cab
  inverse R.cab = R.bca
  inverse R.cba = R.cba
  unorder : {B : Type₀} (o : R.Order) (w : R.Triple B) → R.order (inverse o) (R.order o w) ≡ w
  unorder R.abc w = refl
  unorder R.acb w = refl
  unorder R.bac w = refl
  unorder R.bca w = refl
  unorder R.cab w = refl
  unorder R.cba w = refl

  three : {B : Type₀} {a b c x y z : B} → a ≡ x → b ≡ y → c ≡ z → (a , b , c) ≡ (x , y , z)
  three p q h i = p i , q i , h i

module Construction (r : ℕ) where
  module E = X.Construction r
  module T = A.Construction r
  j = E.j
  embed : Vertex → ℕ
  embed v0 = 0
  embed v1 = 1
  embed v2 = 2
  embed v3 = 3
  embed v4 = 4
  embed prev = 4 + r
  embed power = j
  embed after = suc j
  embed next = suc (suc j)
  realize : Arrow → ℕ × ℕ
  realize (a , b) = embed a , embed b
  candidate : Label → R.Triple (ℕ × ℕ)
  candidate l = map₃ realize (edges l)
  Matches : R.Triple Cell → Type₀
  Matches w = Σ[ l ∈ Label ] Σ[ o ∈ R.Order ] map₃ endpoint w ≡ R.order o (candidate l)
  private
    invalid : (c : Cell) (a b : ℕ) → start c ≡ a → end c ≡ b → b ≤ a → ⊥
    invalid c a b p q bound = <-irrefl (≤-trans (subst2 _<_ p q (advances c)) bound)
    match : (x y z : Cell) → E.Shape x y z → Matches (x , y , z)
    match x y z (E.all-odd sx sy sz (D.first b (inl (c , e)))) = odds , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.all-odd sx sy sz (D.first b (inr (c , e)))) = odds , R.acb , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.all-odd sx sy sz (D.middle b (inl (c , e)))) = odds , R.bac , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.all-odd sx sy sz (D.middle b (inr (c , e)))) = odds , R.bca , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.all-odd sx sy sz (D.last b (inl (c , e)))) = odds , R.cab , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.all-odd sx sy sz (D.last b (inr (c , e)))) = odds , R.cba , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.short-tail sx _ _ (inl (Pair.neighbours sy ey sz ez))) = neighbours , R.abc , three (cong endpoint sx) (cong₂ _,_ sy ey) (cong₂ _,_ sz ez)
    match x y z (E.short-tail sx _ _ (inl (Pair.long-square sy common ey ez))) = square , R.abc , three (cong endpoint sx) (cong₂ _,_ (N.injSuc sy) ey) (cong₂ _,_ (common ∙ N.injSuc sy) ez)
    match x y z (E.short-tail sx _ _ (inr (Pair.neighbours sy ey sz ez))) = neighbours , R.acb , three (cong endpoint sx) (cong₂ _,_ sz ez) (cong₂ _,_ sy ey)
    match x y z (E.short-tail sx _ _ (inr (Pair.long-square sy common ey ez))) = square , R.acb , three (cong endpoint sx) (cong₂ _,_ (common ∙ N.injSuc sy) ez) (cong₂ _,_ (N.injSuc sy) ey)
    match x y z (E.mixed-table sx _ sy _ (T.low sz (D.first b (inl (c , e))))) = l₁ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.low sz (D.first b (inr (c , e))))) = l₂ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.low sz (D.middle b (inl (c , e))))) = l₃ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.low sz (D.middle b (inr (c , e))))) = l₄ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.low sz (D.last b (inl (c , e))))) = l₅ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.low sz (D.last b (inr (c , e))))) = l₆ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.middle sz (D.first b (inl (c , e))))) = m₁ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.middle sz (D.first b (inr (c , e))))) = m₁ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.middle sz (D.middle b (inl (c , e))))) = m₂ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.middle sz (D.middle b (inr (c , e))))) = Empty.rec (invalid z j 2 sz e (suc-≤-suc (suc-≤-suc zero-≤)))
    match x y z (E.mixed-table sx _ sy _ (T.middle sz (D.last b (inl (c , e))))) = m₂ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.middle sz (D.last b (inr (c , e))))) = Empty.rec (invalid z j 2 sz e (suc-≤-suc (suc-≤-suc zero-≤)))
    match x y z (E.mixed-table sx _ sy _ (T.high sz (D.first b (inl (c , e))))) = t₁ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.high sz (D.first b (inr (c , e))))) = Empty.rec (invalid z (suc j) j sz e ≤-sucℕ)
    match x y z (E.mixed-table sx _ sy _ (T.high sz (D.middle b (inl (c , e))))) = t₂ , R.abc , three (cong₂ _,_ sx b) (cong₂ _,_ sy c) (cong₂ _,_ sz e)
    match x y z (E.mixed-table sx _ sy _ (T.high sz (D.middle b (inr (c , e))))) = Empty.rec (invalid z (suc j) 2 sz e (suc-≤-suc (suc-≤-suc zero-≤)))
    match x y z (E.mixed-table sx _ sy _ (T.high sz (D.last b (inl (c , e))))) = Empty.rec (invalid z (suc j) j sz e ≤-sucℕ)
    match x y z (E.mixed-table sx _ sy _ (T.high sz (D.last b (inr (c , e))))) = Empty.rec (invalid z (suc j) 2 sz e (suc-≤-suc (suc-≤-suc zero-≤)))

  exhaustive : (w : R.Triple Cell) → R.total w ≡ E.internal → Matches w
  exhaustive w total = let
    o , sorted = E.exhaustive w total
    v = R.order o w
    l , t , eq = match (v .fst) (v .snd .fst) (v .snd .snd) sorted
    in l , compose (inverse o) t ,
       sym (unorder o (map₃ endpoint w))
       ∙ cong (R.order (inverse o)) (sym (map-order endpoint o w) ∙ eq)
       ∙ composition (inverse o) t (candidate l)
