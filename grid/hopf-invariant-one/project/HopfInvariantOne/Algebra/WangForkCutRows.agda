{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangForkCutRows where

-- A nonminimal fork has a nonzero actual cut coefficient. In the
-- interior case the start and the remaining interval length can vary
-- independently. The projection discards cuts inside both gaps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties
import Cubical.Data.Sigma
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.List.Base using (map)
open import Cubical.Data.Maybe.Base using (Maybe; just)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Earlier

fork : (s k : ℕ) → R.Triple E.Arrow
fork s k = (0 , 1) , (s , suc s) , (s , k)
probe : (s k : ℕ) → P.Four
probe s k = (0 , 1) , (s , suc s) , (s , suc s) , (suc s , k)

private
  word = Earlier.asList
  finite-high : (o : R.Order) → P.parity (P.read (probe 2 4)) (E.cuts (word (R.order o (fork 2 4)))) ≡ true
  finite-high R.abc = refl
  finite-high R.acb = refl
  finite-high R.bac = refl
  finite-high R.bca = refl
  finite-high R.cab = refl
  finite-high R.cba = refl
  finite-low : (o : R.Order) → P.parity (P.read (probe 0 2)) (E.cuts (word (R.order o (fork 0 2)))) ≡ true
  finite-low R.abc = refl
  finite-low R.acb = refl
  finite-low R.bac = refl
  finite-low R.bca = refl
  finite-low R.cab = refl
  finite-low R.cba = refl

  -- All fixed numerals here are endpoints of the reduced intervals.
  zero-two : (a : ℕ) → I.Gap.embed 2 a 0 ≡ 0
  zero-two zero = refl
  zero-two (suc a) = cong (I.raise 2) (zero-two a)
  one-two : (a : ℕ) → I.Gap.embed 2 a 1 ≡ 1
  one-two zero = refl
  one-two (suc a) = cong (I.raise 2) (one-two a)
  high-two : (a x : ℕ) → I.Gap.embed 2 a (2 + x) ≡ 2 + (a + x)
  high-two zero x = refl
  high-two (suc a) x = cong (I.raise 2) (high-two a x)

  fixed-four : (b : ℕ) → (I.Gap.embed 4 b 0 ≡ 0) Cubical.Data.Sigma.×
    (I.Gap.embed 4 b 1 ≡ 1) Cubical.Data.Sigma.× (I.Gap.embed 4 b 2 ≡ 2) Cubical.Data.Sigma.× (I.Gap.embed 4 b 3 ≡ 3)
  fixed-four zero = refl , refl , refl , refl
  fixed-four (suc b) = cong (I.raise 4) (fixed-four b .fst) , cong (I.raise 4) (fixed-four b .snd .fst) ,
    cong (I.raise 4) (fixed-four b .snd .snd .fst) , cong (I.raise 4) (fixed-four b .snd .snd .snd)
  high-four : (b : ℕ) → I.Gap.embed 4 b 4 ≡ 4 + b
  high-four zero = refl
  high-four (suc b) = cong (I.raise 4) (high-four b)

module AtZero (b : ℕ) where
  k = 2 + b
  module G = E.Gap 2 b
  read = P.Pullback.apply G.project (probe 0 2)
  private
    lifted : T.map₃ G.embed (fork 0 2) ≡ fork 0 k
    lifted i = (zero-two b i , one-two b i) , (zero-two b i , one-two b i) ,
      (zero-two b i , (high-two b 0 ∙ cong (2 +_) (Cubical.Data.Nat.Properties.+-zero b)) i)
  nonzero : (o : R.Order) → P.parity read (E.cuts (word (R.order o (fork 0 k)))) ≡ true
  nonzero o = cong (λ w → P.parity read (E.cuts w)) (sym (cong word
      (T.map-order G.embed o (fork 0 2) ∙ cong (R.order o) lifted)))
    ∙ P.Restrict.matrix 2 b (probe 0 2) (word (R.order o (fork 0 2))) ∙ finite-low o

module Interior (a b : ℕ) where
  private
    e : ℕ → ℕ
    e = λ v → I.Gap.embed 2 a (I.Gap.embed 4 b v)
    project : ℕ → Maybe ℕ
    project = λ v → I.bind (I.Gap.project 2 a v) (I.Gap.project 4 b)
    section : (v : ℕ) → project (e v) ≡ just v
    section v = cong (λ z → I.bind z (I.Gap.project 4 b)) (I.Gap.retract 2 a (I.Gap.embed 4 b v)) ∙ I.Gap.retract 4 b v
    interval : (u v : ℕ) → I.prune project (I.inside (e u) (e v)) ≡ I.inside u v
    interval u v = I.prune-bind (I.Gap.project 2 a) (I.Gap.project 4 b) (I.inside (e u) (e v))
      ∙ cong (I.prune (I.Gap.project 4 b)) (I.Gap.interval 2 a (I.Gap.embed 4 b u) (I.Gap.embed 4 b v)) ∙ I.Gap.interval 4 b u v
  module G = E.Along e project section interval
  read = P.Pullback.apply G.project (probe 2 4)
  s = 2 + a
  k = 4 + (a + b)
  private
    z = cong (I.Gap.embed 2 a) (fixed-four b .fst) ∙ zero-two a
    o = cong (I.Gap.embed 2 a) (fixed-four b .snd .fst) ∙ one-two a
    low = cong (I.Gap.embed 2 a) (fixed-four b .snd .snd .fst) ∙ high-two a 0 ∙ cong (2 +_) (Cubical.Data.Nat.Properties.+-zero a)
    next = cong (I.Gap.embed 2 a) (fixed-four b .snd .snd .snd) ∙ high-two a 1
      ∙ cong (2 +_) (Cubical.Data.Nat.Properties.+-suc a 0 ∙ cong suc (Cubical.Data.Nat.Properties.+-zero a))
    high = cong (I.Gap.embed 2 a) (high-four b) ∙ high-two a (2 + b)
      ∙ cong (2 +_) (Cubical.Data.Nat.Properties.+-suc a (suc b) ∙ cong suc (Cubical.Data.Nat.Properties.+-suc a b))
    lifted : T.map₃ G.embed (fork 2 4) ≡ fork s k
    lifted i = (z i , o i) , (low i , next i) , (low i , high i)

  nonzero : (o : R.Order) → P.parity read (E.cuts (word (R.order o (fork s k)))) ≡ true
  nonzero ord = cong (λ w → P.parity read (E.cuts w)) (sym (cong word
      (T.map-order G.embed ord (fork 2 4) ∙ cong (R.order ord) lifted)))
    ∙ P.parity-cong (P.Pullback.computes G.project (probe 2 4)) literal
    ∙ P.parity-prune (P.read (probe 2 4)) (E.all? G.project) literal
    ∙ cong (P.parity (P.read (probe 2 4))) (G.theorem (word (R.order ord (fork 2 4)))) ∙ finite-high ord
    where literal = E.cuts (map G.embed (word (R.order ord (fork 2 4))))
