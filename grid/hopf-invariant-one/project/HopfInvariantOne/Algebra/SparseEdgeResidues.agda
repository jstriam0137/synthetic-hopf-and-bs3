{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseEdgeResidues where

-- Modulo four, an edge of start zero is 1 exactly for the short
-- edge 01 and otherwise 3; start one is 2, and higher starts give 0.
-- The complete finite residue split below applies to arbitrary,
-- unbounded edge endpoints.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
open import HopfInvariantOne.Algebra.MilnorInternalGrading using (xiDegree)
open import HopfInvariantOne.Algebra.BinaryEdgeEndpoints using (Cell; degree)

quad : ℕ → ℕ
quad a = (a + a) + (a + a)
remainder : ℕ → ℕ
remainder zero = 0
remainder (suc zero) = 1
remainder (suc (suc zero)) = 2
remainder (suc (suc (suc zero))) = 3
remainder (suc (suc (suc (suc n)))) = remainder n
private
  q-step : (k a : ℕ) → k + quad (suc a) ≡ 4 + (k + quad a)
  q-step k a = solveℕ!
  collect : (a b c x y z : ℕ) → (a + quad x) + ((b + quad y) + (c + quad z)) ≡ (a + (b + c)) + quad (x + (y + z))
  collect a b c x y z = solveℕ!
  odd-three : (a : ℕ) → suc (suc (a + a) + suc (a + a)) ≡ 3 + quad a
  odd-three a = solveℕ!
  one-start : (a : ℕ) → suc (a + a) · 2 ≡ 2 + quad a
  one-start a = solveℕ!
  high-start : (a b : ℕ) → a · ((b + b) + (b + b)) ≡ quad (a · b)
  high-start a b = solveℕ!

shift : (k a : ℕ) → remainder (k + quad a) ≡ remainder k
shift k zero = cong remainder (N.+-zero k)
shift k (suc a) = cong remainder (q-step k a) ∙ shift k a

data Kind : Type₀ where shortOdd longOdd startOne startHigh : Kind
code : Kind → ℕ
code shortOdd = 1
code longOdd = 3
code startOne = 2
code startHigh = 0
private
  classify : ℕ → ℕ → Kind
  classify zero zero = shortOdd
  classify zero (suc j) = longOdd
  classify (suc zero) j = startOne
  classify (suc (suc t)) j = startHigh
  high-part : ℕ → ℕ → ℕ
  high-part zero zero = 0
  high-part zero (suc j) = xiDegree j
  high-part (suc zero) j = xiDegree j
  high-part (suc (suc t)) j = degree (j , t)
kind : Cell → Kind
kind (j , t) = classify t j
quotient : Cell → ℕ
quotient (j , t) = high-part t j

decomposition : (x : Cell) → degree x ≡ code (kind x) + quad (quotient x)
decomposition (zero , zero) = refl
decomposition (suc j , zero) = N.·-identityʳ _ ∙ odd-three (xiDegree j)
decomposition (j , suc zero) = one-start (xiDegree j)
decomposition (j , suc (suc t)) = high-start (xiDegree (suc j)) (P t)

data Order : Type₀ where abc acb bac bca cab cba : Order
Triple : Type₀ → Type₀
Triple X = X × X × X
order : {X : Type₀} → Order → Triple X → Triple X
order abc (a , b , c) = a , b , c
order acb (a , b , c) = a , c , b
order bac (a , b , c) = b , a , c
order bca (a , b , c) = b , c , a
order cab (a , b , c) = c , a , b
order cba (a , b , c) = c , b , a
kinds : Triple Cell → Triple Kind
kinds (a , b , c) = kind a , kind b , kind c
order-kinds : (s : Order) (x : Triple Cell) → order s (kinds x) ≡ kinds (order s x)
order-kinds abc x = refl
order-kinds acb x = refl
order-kinds bac x = refl
order-kinds bca x = refl
order-kinds cab x = refl
order-kinds cba x = refl
total : Triple Cell → ℕ
total (a , b , c) = degree a + (degree b + degree c)
private
  rearrange : (s : Order) (x y z : ℕ) → let w = order s (x , y , z) in w .fst + (w .snd .fst + w .snd .snd) ≡ x + (y + z)
  rearrange abc x y z = refl
  rearrange acb x y z = solveℕ!
  rearrange bac x y z = solveℕ!
  rearrange bca x y z = solveℕ!
  rearrange cab x y z = solveℕ!
  rearrange cba x y z = solveℕ!
total-order : (s : Order) (x : Triple Cell) → total (order s x) ≡ total x
total-order abc (a , b , c) = rearrange abc (degree a) (degree b) (degree c)
total-order acb (a , b , c) = rearrange acb (degree a) (degree b) (degree c)
total-order bac (a , b , c) = rearrange bac (degree a) (degree b) (degree c)
total-order bca (a , b , c) = rearrange bca (degree a) (degree b) (degree c)
total-order cab (a , b , c) = rearrange cab (degree a) (degree b) (degree c)
total-order cba (a , b , c) = rearrange cba (degree a) (degree b) (degree c)

Odd Even : Kind → Type₀
Odd shortOdd = Unit
Odd longOdd = Unit
Odd startOne = ⊥
Odd startHigh = ⊥
Even shortOdd = ⊥
Even longOdd = ⊥
Even startOne = Unit
Even startHigh = Unit

data Normal : Triple Kind → Type₀ where
  odd-edges : {a b c : Kind} → Odd a → Odd b → Odd c → Normal (a , b , c)
  short-edge : {a b : Kind} → Even a → Even b → Normal (shortOdd , a , b)
  long-edge : Normal (longOdd , startOne , startHigh)

finite-residues : (a b c : Kind) → remainder (code a + (code b + code c)) ≡ 1
  → Σ[ s ∈ Order ] Normal (order s (a , b , c))
finite-residues shortOdd shortOdd shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd shortOdd longOdd same = abc , odd-edges tt tt tt
finite-residues shortOdd shortOdd startOne same = Empty.rec (N.znots same)
finite-residues shortOdd shortOdd startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd longOdd shortOdd same = abc , odd-edges tt tt tt
finite-residues shortOdd longOdd longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd longOdd startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd longOdd startHigh same = Empty.rec (N.znots same)
finite-residues shortOdd startOne shortOdd same = Empty.rec (N.znots same)
finite-residues shortOdd startOne longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd startOne startOne same = abc , short-edge tt tt
finite-residues shortOdd startOne startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd startHigh shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd startHigh longOdd same = Empty.rec (N.znots same)
finite-residues shortOdd startHigh startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues shortOdd startHigh startHigh same = abc , short-edge tt tt
finite-residues longOdd shortOdd shortOdd same = abc , odd-edges tt tt tt
finite-residues longOdd shortOdd longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd shortOdd startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd shortOdd startHigh same = Empty.rec (N.znots same)
finite-residues longOdd longOdd shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd longOdd longOdd same = abc , odd-edges tt tt tt
finite-residues longOdd longOdd startOne same = Empty.rec (N.znots same)
finite-residues longOdd longOdd startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd startOne shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd startOne longOdd same = Empty.rec (N.znots same)
finite-residues longOdd startOne startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd startOne startHigh same = abc , long-edge
finite-residues longOdd startHigh shortOdd same = Empty.rec (N.znots same)
finite-residues longOdd startHigh longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues longOdd startHigh startOne same = acb , long-edge
finite-residues longOdd startHigh startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne shortOdd shortOdd same = Empty.rec (N.znots same)
finite-residues startOne shortOdd longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne shortOdd startOne same = bac , short-edge tt tt
finite-residues startOne shortOdd startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne longOdd shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne longOdd longOdd same = Empty.rec (N.znots same)
finite-residues startOne longOdd startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne longOdd startHigh same = bac , long-edge
finite-residues startOne startOne shortOdd same = cab , short-edge tt tt
finite-residues startOne startOne longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne startOne startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne startOne startHigh same = Empty.rec (N.znots same)
finite-residues startOne startHigh shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startOne startHigh longOdd same = cab , long-edge
finite-residues startOne startHigh startOne same = Empty.rec (N.znots same)
finite-residues startOne startHigh startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh shortOdd shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh shortOdd longOdd same = Empty.rec (N.znots same)
finite-residues startHigh shortOdd startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh shortOdd startHigh same = bac , short-edge tt tt
finite-residues startHigh longOdd shortOdd same = Empty.rec (N.znots same)
finite-residues startHigh longOdd longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh longOdd startOne same = bca , long-edge
finite-residues startHigh longOdd startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh startOne shortOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh startOne longOdd same = cba , long-edge
finite-residues startHigh startOne startOne same = Empty.rec (N.znots same)
finite-residues startHigh startOne startHigh same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh startHigh shortOdd same = cab , short-edge tt tt
finite-residues startHigh startHigh longOdd same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh startHigh startOne same = Empty.rec (N.snotz (N.injSuc same))
finite-residues startHigh startHigh startHigh same = Empty.rec (N.znots same)

exhaustive : (x : Triple Cell) (q : ℕ) → total x ≡ 1 + quad q → Σ[ s ∈ Order ] Normal (kinds (order s x))
exhaustive (a , b , c) q equal = choices .fst , subst Normal (order-kinds (choices .fst) (a , b , c)) (choices .snd)
  where
  r = code (kind a) + (code (kind b) + code (kind c))
  t = quotient a + (quotient b + quotient c)
  decomp : total (a , b , c) ≡ r + quad t
  decomp = cong₂ _+_ (decomposition a) (cong₂ _+_ (decomposition b) (decomposition c))
    ∙ collect (code (kind a)) (code (kind b)) (code (kind c)) (quotient a) (quotient b) (quotient c)
  choices = finite-residues (kind a) (kind b) (kind c)
    (sym (shift r t) ∙ cong remainder (sym decomp ∙ equal) ∙ shift 1 q)
