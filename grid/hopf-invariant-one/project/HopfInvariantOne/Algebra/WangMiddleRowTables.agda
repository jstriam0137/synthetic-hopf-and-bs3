{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangMiddleRowTables where

-- Three sparse row identities in an arbitrary shared-weight interval.
-- Each equality computes an actual cut-parity probe in every ordering.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_; Bool→Type)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (module MaybePath)
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.WangMiddleFiniteCuts as F
import HopfInvariantOne.Algebra.WangMiddleProjectedRows as W

private
  read : P.Four → ℕ → W.Side → ℕ → R.Order → Bool
  read q k s u o = P.parity (P.read q) (E.cuts (Cut.asList (R.order o (W.path s u k))))
  iso-bool : (a b : Bool) → (Bool→Type a → Bool→Type b) → (Bool→Type b → Bool→Type a) → a ≡ b
  iso-bool false false f g = refl
  iso-bool false true f g = Empty.rec (g tt)
  iso-bool true false f g = Empty.rec (f tt)
  iso-bool true true f g = refl

module Gate (t a b : ℕ) where
  private module V = W.Window t a b
  module G = V.G
  zero-mask : (m : Maybe ℕ) → V.masked (λ _ → false) m ≡ false
  zero-mask nothing = refl
  zero-mask (just _) = refl
  sum-mask : (f g : ℕ → Bool) (m : Maybe ℕ) → V.masked (λ x → f x ⊕ g x) m ≡ V.masked f m ⊕ V.masked g m
  sum-mask f g nothing = refl
  sum-mask f g (just x) = refl
  singleton : (u v : ℕ) → V.masked (_≡ᵇ v) (G.proj u) ≡ (u ≡ᵇ G.emb v)
  singleton u v = choose (G.proj u) refl
    where
    choose : (m : Maybe ℕ) → G.proj u ≡ m → V.masked (_≡ᵇ v) m ≡ (u ≡ᵇ G.emb v)
    choose nothing h = iso-bool false _ Empty.rec (λ bit → MaybePath.encode nothing (just v)
      (sym h ∙ cong G.proj (N.≡ᵇ→≡ bit) ∙ G.section v) .lower)
    choose (just z) h = iso-bool (z ≡ᵇ v) _
      (λ bit → N.≡→≡ᵇ (sym (G.inverse u z h) ∙ cong G.emb (N.≡ᵇ→≡ bit)))
      (λ bit → N.≡→≡ᵇ (MaybePath.encode (just z) (just v) (sym h ∙ cong G.proj (N.≡ᵇ→≡ bit) ∙ G.section v)))

module PairRow (b : ℕ) where
  module V = W.Window 0 0 b
  module M = Gate 0 0 b
  q = F.row₂
  fork : (o : R.Order) → V.G.measure q o (F.fork V.k) ≡ true
  fork o = V.at-fork q o ∙ F.row₂-A o
  pair : (o : R.Order) → V.G.measure q o (F.left 2 V.k) ≡ true
  pair o = V.at-pair q o ∙ F.row₂-B₂ o
  path : (o : R.Order) (s : W.Side) (n : ℕ) → (3 + n) < V.k → V.G.measure q o (W.path s (3 + n) V.k) ≡ false
  path o s n lt = V.at-path q o s (λ _ → false) (λ u impossible → Empty.rec (¬-<-zero
    (pred-≤-pred (pred-≤-pred (pred-≤-pred impossible))))) n lt ∙ M.zero-mask (V.G.proj (3 + n))

module TripleRow (a b : ℕ) where
  module V = W.Window 1 a b
  module M = Gate 1 a b
  q = F.row₃
  fork : (o : R.Order) → V.G.measure q o (F.fork V.k) ≡ true
  fork o = V.at-fork q o ∙ F.row₃-A o
  pair : (o : R.Order) → V.G.measure q o (F.left 2 V.k) ≡ false
  pair o = V.at-pair q o ∙ F.row₃-B₂ o
  path : (o : R.Order) (s : W.Side) (n : ℕ) → (3 + n) < V.k →
    V.G.measure q o (W.path s (3 + n) V.k) ≡ ((3 + n) ≡ᵇ V.G.emb 3)
  path o s n lt = V.at-path q o s (_≡ᵇ 3) base n lt ∙ M.singleton (3 + n) 3
    where
    small : (side : W.Side) → read q 4 side 3 o ≡ true
    small W.left = F.row₃-B₃ o
    small W.right = F.row₃-C₃ o
    base : (v : ℕ) (below : (3 + v) < 4) → read q 4 s (3 + v) o ≡ ((3 + v) ≡ᵇ 3)
    base zero below = small s
    base (suc v) below = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred below)))))

module AdjacentRow (a b : ℕ) where
  module V = W.Window 2 a b
  module M = Gate 2 a b
  q = F.row₃₄
  fork : (o : R.Order) → V.G.measure q o (F.fork V.k) ≡ false
  fork o = V.at-fork q o ∙ F.row₃₄-A o
  pair : (o : R.Order) → V.G.measure q o (F.left 2 V.k) ≡ false
  pair o = V.at-pair q o ∙ F.row₃₄-B₂ o
  left : (o : R.Order) (n : ℕ) → (3 + n) < V.k →
    V.G.measure q o (F.left (3 + n) V.k) ≡ ((3 + n) ≡ᵇ V.G.emb 3) ⊕ ((3 + n) ≡ᵇ V.G.emb 4)
  left o n lt = V.at-path q o W.left (λ v → (v ≡ᵇ 3) ⊕ (v ≡ᵇ 4)) base n lt ∙ M.sum-mask (_≡ᵇ 3) (_≡ᵇ 4) (V.G.proj (3 + n))
    ∙ cong₂ _⊕_ (M.singleton (3 + n) 3) (M.singleton (3 + n) 4)
    where
    base : (v : ℕ) (below : (3 + v) < 5) → read q 5 W.left (3 + v) o ≡ ((3 + v) ≡ᵇ 3) ⊕ ((3 + v) ≡ᵇ 4)
    base zero below = F.row₃₄-B₃ o
    base 1 below = F.row₃₄-B₄ o
    base (suc (suc v)) below = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred below))))))
  right : (o : R.Order) (n : ℕ) → (3 + n) < V.k → V.G.measure q o (F.right (3 + n) V.k) ≡ false
  right o n lt = V.at-path q o W.right (λ _ → false) base n lt ∙ M.zero-mask (V.G.proj (3 + n))
    where
    base : (v : ℕ) (below : (3 + v) < 5) → read q 5 W.right (3 + v) o ≡ false
    base zero below = F.row₃₄-C₃ o
    base 1 below = F.row₃₄-C₄ o
    base (suc (suc v)) below = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred below))))))
