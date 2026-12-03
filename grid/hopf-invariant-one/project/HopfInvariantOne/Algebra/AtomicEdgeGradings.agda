{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicEdgeGradings where

-- Every term of the actual cobar boundary computed in AtomicEdgeSplitting
-- preserves internal degree and lowers May weight by exactly one.
-- In particular all terms still fit the finite internal-degree rectangle.

open import Cubical.Foundations.Prelude
import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorInternalGrading as G
import HopfInvariantOne.Algebra.MilnorCoassociativity as Powers
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Bounds
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flat
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atom

data Each {A : Type₀} (P : A → Type₀) : List A → Type₀ where
  nil : Each P []
  cons : ∀ {a l} → P a → Each P l → Each P (a ∷ l)

each-map : {A B : Type₀} {P : A → Type₀} {Q : B → Type₀} (f : A → B) {l : List A}
  → ((x : A) → P x → Q (f x)) → Each P l → Each Q (map f l)
each-map f each nil = nil
each-map f each (cons {a} a-good tail) = cons (each a a-good) (each-map f each tail)

each-append : {A : Type₀} {P : A → Type₀} {l m : List A} → Each P l → Each P m → Each P (l ++ m)
each-append nil z = z
each-append (cons a xs) z = cons a (each-append xs z)

power-add : (a b : ℕ) → CF.twoPower (a + b) ≡ CF.twoPower a · CF.twoPower b
power-add zero b = sym (Nat.·-identityˡ _)
power-add (suc a) b = cong₂ _+_ (power-add a b) (power-add a b) ∙ Nat.·-distribʳ _ _ _

private
  shuffle : (a b c d : ℕ) → a · (d · b) + (c · d + 0) ≡ (b · a + c) · d
  shuffle a b c d = solveℕ!
  may-shuffle : (a b : ℕ) → suc (S.mayCost (a , 0) + (S.mayCost (b , 0) + 0)) ≡ S.mayCost (suc a + b , 0)
  may-shuffle a b = solveℕ!

edge-internal : (a i t : ℕ) → S.sumWord 2 S.internalCost ((a , t + suc i) , (i , t) , tt)
  ≡ S.internalCost (suc a + i , t)
edge-internal a i t = cong (λ x → G.xiDegree (suc a) · x + (G.xiDegree (suc i) · CF.twoPower t + 0))
    (power-add t (suc i))
  ∙ shuffle (G.xiDegree (suc a)) (CF.twoPower (suc i)) (G.xiDegree (suc i)) (CF.twoPower t)
  ∙ cong (λ a → a · CF.twoPower t) (cong (λ v → v · G.xiDegree (suc a) + G.xiDegree (suc i)) (sym (Powers.twoPower-agrees (suc i))) ∙ G.degree-split (suc a) (suc i)
    ∙ cong G.xiDegree (cong suc (Nat.+-suc a i)))

ForEdge : (j i t : ℕ) → T.Word 2 → Type₀
ForEdge j i t w = (S.sumWord 2 S.internalCost w ≡ S.internalCost (j + i , t))
  × (suc (S.sumWord 2 S.mayCost w) ≡ S.mayCost (j + i , t))

edge-grades : (j i t : ℕ) → Each (ForEdge j i t) (Cuts.edge j i t)
edge-grades zero i t = nil
edge-grades (suc j) i t = cons (edge-internal j i t , may-shuffle j i)
  (subst (λ h → Each (λ z → (S.sumWord 2 S.internalCost z ≡ S.internalCost (h , t))
      × (suc (S.sumWord 2 S.mayCost z) ≡ S.mayCost (h , t))) (Cuts.edge j (suc i) t))
    (Nat.+-suc j i) (edge-grades j (suc i) t))

Grade : (n : ℕ) → T.Word n → T.Word (suc n) → Type₀
Grade n x y = (S.sumWord (suc n) S.internalCost y ≡ S.sumWord n S.internalCost x)
  × (suc (S.sumWord (suc n) S.mayCost y) ≡ S.sumWord n S.mayCost x)

cut-grades : (n : ℕ) (x : T.Word n) → Each (Grade n x) (Cuts.cuts n x)
cut-grades zero tt = nil
cut-grades (suc n) ((j , t) , x) = each-append
  (each-map {P = ForEdge j 0 t} {Q = Grade (suc n) ((j , t) , x)} (λ z → T.append 2 n z x)
    (λ z h → (S.sum-append 2 n S.internalCost z x ∙ cong (_+ S.sumWord n S.internalCost x) (h .fst ∙ cong (λ a → S.internalCost (a , t)) (Nat.+-zero j))) ,
      (cong suc (S.sum-append 2 n S.mayCost z x) ∙ cong (_+ S.sumWord n S.mayCost x) (h .snd ∙ cong (λ a → S.mayCost (a , t)) (Nat.+-zero j))))
    (edge-grades j 0 t))
  (each-map {P = Grade n x} {Q = Grade (suc n) ((j , t) , x)} ((j , t) ,_)
    (λ z h → cong (S.internalCost (j , t) +_) (h .fst) ,
      (sym (Nat.+-suc (S.mayCost (j , t)) (S.sumWord (suc n) S.mayCost z)) ∙ cong (S.mayCost (j , t) +_) (h .snd))) (cut-grades n x))

private
  first≤product : (a b : ℕ) → 1 ≤ b → a ≤ a · b
  first≤product a b pos = subst (_≤ a · b) (Nat.·-identityʳ a) (≤-·ˡ {k = a} pos)
  second≤product : (a b : ℕ) → 1 ≤ a → b ≤ a · b
  second≤product a b pos = subst (_≤ a · b) (Nat.·-identityˡ b) (≤-·ʳ {k = b} pos)

cell-bounds : (j t : ℕ) → (j < S.internalCost (j , t)) × (t < S.internalCost (j , t))
cell-bounds j t = ≤-trans (Bounds.index-below-xiDegree (suc j)) (first≤product _ _ power-pos) ,
  ≤-trans (Bounds.degree-below-power t) (second≤product _ _ xi-pos)
  where
  power-pos = ≤-trans (suc-≤-suc {m = 0} {n = t} zero-≤) (Bounds.degree-below-power t)
  xi-pos = ≤-trans (suc-≤-suc {m = 0} {n = j} zero-≤) (Bounds.index-below-xiDegree (suc j))

module Fit (d : ℕ) where
  private module P = Flat.Rectangle d d
  embed : (n : ℕ) (w : T.Word n) → S.sumWord n S.internalCost w ≤ d → Atom.Construction.Word (d · d) n
  embed zero tt below = tt
  embed (suc n) ((j , t) , w) below = P.indices .fst (FP.fromℕ' d j jbound , FP.fromℕ' d t tbound) ,
    embed n w (≤-trans ≤SumRight below)
    where
    here : S.internalCost (j , t) ≤ d
    here = ≤-trans ≤SumLeft below
    jbound = <≤-trans (cell-bounds j t .fst) here
    tbound = <≤-trans (cell-bounds j t .snd) here
  expand : (n : ℕ) (w : T.Word n) (below : S.sumWord n S.internalCost w ≤ d)
    → T.Rectangle.expand d d n (embed n w below) ≡ w
  expand zero tt below = refl
  expand (suc n) ((j , t) , w) below = cong₂ _,_
    (cong (λ pair → F.toℕ (pair .fst) , F.toℕ (pair .snd)) (Cubical.Foundations.Equiv.retEq P.indices (FP.fromℕ' d j jb , FP.fromℕ' d t tb))
      ∙ cong₂ _,_ (FP.toFromId' d j jb) (FP.toFromId' d t tb))
    (expand n w (≤-trans ≤SumRight below))
    where
    here : S.internalCost (j , t) ≤ d
    here = ≤-trans ≤SumLeft below
    jb = <≤-trans (cell-bounds j t .fst) here
    tb = <≤-trans (cell-bounds j t .snd) here
