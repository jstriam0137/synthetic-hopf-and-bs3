{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17MayRows where

-- The six rows distinguish all required columns and supply the two
-- kernel equations at weight seven. All orders are checked by reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool.Base using (Bool; true; _⊕_; Bool→Type)
open import Cubical.Data.Maybe.Base using (just)
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut
import HopfInvariantOne.Algebra.WangThirdMayFamilies as F
import HopfInvariantOne.Algebra.Cutoff17MayColumns as C
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Table
open C using (Label)
open C.Label

code : Label → ℕ
code fork0 = 0
code fork1 = 1
code fork2 = 2
code standard = 3
code pair = 4
code left3 = 5
code right3 = 6
code square = 7
code mixed = 8
decode : ℕ → Label
decode 0 = fork0
decode 1 = fork1
decode 2 = fork2
decode 3 = standard
decode 4 = pair
decode 5 = left3
decode 6 = right3
decode 7 = square
decode 8 = mixed
decode _ = standard
back : (l : Label) → decode (code l) ≡ l
back fork0 = refl
back fork1 = refl
back fork2 = refl
back standard = refl
back pair = refl
back left3 = refl
back right3 = refl
back square = refl
back mixed = refl

flag : Label → Label → Bool
flag q l = code l ≡ᵇ code q
self : (l : Label) → flag l l ≡ true
self fork0 = refl
self fork1 = refl
self fork2 = refl
self standard = refl
self pair = refl
self left3 = refl
self right3 = refl
self square = refl
self mixed = refl

selected : (q l : Label) → flag q l ≡ true → l ≡ q
selected q l h = sym (back l) ∙ cong decode (N.≡ᵇ→≡ (subst Bool→Type (sym h) tt)) ∙ back q

data Row : Type₀ where
  initial interior odd exceptional paired triple : Row

probe : Row → P.Four
probe initial = (0 , 1) , (0 , 1) , (0 , 1) , (0 , 2)
probe interior = (0 , 1) , (0 , 1) , (2 , 3) , (3 , 4)
probe odd = (0 , 1) , (0 , 1) , (0 , 3) , (1 , 2)
probe exceptional = (0 , 1) , (0 , 1) , (1 , 3) , (2 , 3)
probe paired = (0 , 1) , (0 , 1) , (1 , 2) , (2 , 4)
probe triple = (0 , 1) , (0 , 1) , (1 , 2) , (1 , 3)

bits : Row → Label → Bool
bits initial l = flag fork0 l
bits interior l = flag fork2 l
bits odd l = flag square l
bits exceptional l = flag mixed l
bits paired l = flag fork1 l ⊕ (flag pair l)
bits triple l = flag fork1 l ⊕ (flag left3 l ⊕ (flag right3 l))

private
  measure : Row → R.Triple E.Arrow → Bool
  measure q v = P.parity (P.Pullback.apply just (probe q)) (E.cuts (Cut.asList v))
  entry : Row → Label → R.Order → Bool
  entry q l o = measure q (R.order o (F.At.edges 0 (C.family l)))
  data Six (f : R.Order → Bool) (b : Bool) : Type₀ where
    six : f R.abc ≡ b → f R.acb ≡ b → f R.bac ≡ b → f R.bca ≡ b → f R.cab ≡ b → f R.cba ≡ b → Six f b
  at : {f : R.Order → Bool} {b : Bool} → Six f b → (o : R.Order) → f o ≡ b
  at (six a b c d e f) R.abc = a
  at (six a b c d e f) R.acb = b
  at (six a b c d e f) R.bac = c
  at (six a b c d e f) R.bca = d
  at (six a b c d e f) R.cab = e
  at (six a b c d e f) R.cba = f
  checked : (q : Row) (l : Label) → Six (entry q l) (bits q l)
  checked initial fork0 = six refl refl refl refl refl refl
  checked initial fork1 = six refl refl refl refl refl refl
  checked initial fork2 = six refl refl refl refl refl refl
  checked initial standard = six refl refl refl refl refl refl
  checked initial pair = six refl refl refl refl refl refl
  checked initial left3 = six refl refl refl refl refl refl
  checked initial right3 = six refl refl refl refl refl refl
  checked initial square = six refl refl refl refl refl refl
  checked initial mixed = six refl refl refl refl refl refl
  checked interior fork0 = six refl refl refl refl refl refl
  checked interior fork1 = six refl refl refl refl refl refl
  checked interior fork2 = six refl refl refl refl refl refl
  checked interior standard = six refl refl refl refl refl refl
  checked interior pair = six refl refl refl refl refl refl
  checked interior left3 = six refl refl refl refl refl refl
  checked interior right3 = six refl refl refl refl refl refl
  checked interior square = six refl refl refl refl refl refl
  checked interior mixed = six refl refl refl refl refl refl
  checked odd fork0 = six refl refl refl refl refl refl
  checked odd fork1 = six refl refl refl refl refl refl
  checked odd fork2 = six refl refl refl refl refl refl
  checked odd standard = six refl refl refl refl refl refl
  checked odd pair = six refl refl refl refl refl refl
  checked odd left3 = six refl refl refl refl refl refl
  checked odd right3 = six refl refl refl refl refl refl
  checked odd square = six refl refl refl refl refl refl
  checked odd mixed = six refl refl refl refl refl refl
  checked exceptional fork0 = six refl refl refl refl refl refl
  checked exceptional fork1 = six refl refl refl refl refl refl
  checked exceptional fork2 = six refl refl refl refl refl refl
  checked exceptional standard = six refl refl refl refl refl refl
  checked exceptional pair = six refl refl refl refl refl refl
  checked exceptional left3 = six refl refl refl refl refl refl
  checked exceptional right3 = six refl refl refl refl refl refl
  checked exceptional square = six refl refl refl refl refl refl
  checked exceptional mixed = six refl refl refl refl refl refl
  checked paired fork0 = six refl refl refl refl refl refl
  checked paired fork1 = six refl refl refl refl refl refl
  checked paired fork2 = six refl refl refl refl refl refl
  checked paired standard = six refl refl refl refl refl refl
  checked paired pair = six refl refl refl refl refl refl
  checked paired left3 = six refl refl refl refl refl refl
  checked paired right3 = six refl refl refl refl refl refl
  checked paired square = six refl refl refl refl refl refl
  checked paired mixed = six refl refl refl refl refl refl
  checked triple fork0 = six refl refl refl refl refl refl
  checked triple fork1 = six refl refl refl refl refl refl
  checked triple fork2 = six refl refl refl refl refl refl
  checked triple standard = six refl refl refl refl refl refl
  checked triple pair = six refl refl refl refl refl refl
  checked triple left3 = six refl refl refl refl refl refl
  checked triple right3 = six refl refl refl refl refl refl
  checked triple square = six refl refl refl refl refl refl
  checked triple mixed = six refl refl refl refl refl refl

module At (d p : ℕ) (degree : d ≡ F.At.d 0) where
  module Col = C.At d (suc p) degree
  module Actual (q : Row) = Table.Construction d p 2 just (probe q)
  table : (q : Row) (i : _) → Actual.energy q i ≡ bits q (Col.label i)
  table q i = cong (measure q) (Col.ordered i .snd) ∙ at (checked q (Col.label i)) (Col.ordered i .fst)
