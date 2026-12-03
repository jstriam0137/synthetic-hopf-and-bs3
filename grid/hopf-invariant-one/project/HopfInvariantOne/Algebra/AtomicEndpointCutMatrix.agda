{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicEndpointCutMatrix where

-- The endpoint-list splitting matrix is the image of the project's
-- actual Milnor/May ordered cut enumeration, word for word, with the
-- same order and multiplicity.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as C
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as B

map-map : {A B C : Type₀} (f : B → C) (g : A → B) (l : List A) → map f (map g l) ≡ map (λ x → f (g x)) l
map-map f g [] = refl
map-map f g (x ∷ l) = cong (f (g x) ∷_) (map-map f g l)
map-append : {A B : Type₀} (f : A → B) (l m : List A) → map f (l ++ m) ≡ map f l ++ map f m
map-append f [] m = refl
map-append f (x ∷ l) m = cong (f x ∷_) (map-append f l m)
map-cong : {A B : Type₀} {f g : A → B} → ((a : A) → f a ≡ g a) → (l : List A) → map f l ≡ map g l
map-cong h [] = refl
map-cong h (a ∷ l) = cong₂ _∷_ (h a) (map-cong h l)

endpoint : T.Cell → E.Arrow
endpoint x = B.start x , B.end x
extract : (n : ℕ) → T.Word n → E.Word
extract zero tt = []
extract (suc n) (c , x) = endpoint c ∷ extract n x

private
  run : ℕ → ℕ → List ℕ
  run zero a = []
  run (suc j) a = a ∷ run j (suc a)
  run-suc : (j a : ℕ) → map suc (run j a) ≡ run j (suc a)
  run-suc zero a = refl
  run-suc (suc j) a = cong (suc a ∷_) (run-suc j (suc a))
  below : (j : ℕ) → I.below j ≡ run j 0
  below zero = refl
  below (suc j) = cong (0 ∷_) (cong (map suc) (below j) ∙ run-suc j 0)
  inside-run : (a j : ℕ) → I.inside a (a + suc j) ≡ run j (suc a)
  inside-run zero j = cong (map suc) (below j) ∙ run-suc j 0
  inside-run (suc a) j = cong (map suc) (inside-run a j) ∙ run-suc j (suc a)
  full : (j t : ℕ) → run j (suc t) ≡ I.inside t (suc j + t)
  full j t = sym (inside-run t j) ∙ cong (I.inside t) (N.+-comm t (suc j))
  embed-rest : E.Word → T.Word 2 → E.Word
  embed-rest w (a , b , tt) = endpoint a ∷ endpoint b ∷ w
  arrow : ℕ → ℕ → E.Arrow
  arrow a b = a , b
  initial : (j i t : ℕ) → suc j + (t + suc i) ≡ suc (suc j + i) + t
  initial j i t = solveℕ!
  index-suc : (t i : ℕ) → t + suc (suc i) ≡ suc (t + suc i)
  index-suc t i = N.+-suc t (suc i)
  list-edges : (j i t : ℕ) (w : E.Word) → map (embed-rest w) (C.edge j i t)
    ≡ map (E.fragments t (suc (j + i) + t) w) (run j (t + suc i))
  list-edges zero i t w = refl
  list-edges (suc j) i t w =
    cong₂ _∷_
      (cong₂ _∷_ (cong (arrow (t + suc i)) (initial j i t))
        (cong (λ a → (t , a) ∷ w) (N.+-comm (suc i) t)))
      (list-edges j (suc i) t w
       ∙ cong₂ (λ v a → map (E.fragments t v w) (run j a))
          (cong (λ u → suc u + t) (N.+-suc j i)) (index-suc t i))
  first-edges : (j t : ℕ) (w : E.Word) → map (embed-rest w) (C.edge j 0 t)
    ≡ map (E.fragments t (suc j + t) w) (I.inside t (suc j + t))
  first-edges j t w = list-edges j 0 t w
    ∙ cong₂ (λ v a → map (E.fragments t v w) (run j a))
        (cong (λ u → suc u + t) (N.+-zero j)) (N.+-comm t 1)
    ∙ cong (map (E.fragments t (suc j + t) w)) (full j t)

theorem : (n : ℕ) (x : T.Word n) → map (extract (suc n)) (C.cuts n x) ≡ E.cuts (extract n x)
theorem zero tt = refl
theorem (suc n) ((j , t) , x) = map-append (extract (suc (suc n))) (map attach (C.edge j 0 t)) (map ((j , t) ,_) (C.cuts n x))
  ∙ cong₂ _++_
    (map-map (extract (suc (suc n))) attach (C.edge j 0 t)
     ∙ map-cong (λ { (a , b , tt) → refl }) (C.edge j 0 t)
     ∙ first-edges j t (extract n x))
    (map-map (extract (suc (suc n))) ((j , t) ,_) (C.cuts n x)
     ∙ sym (map-map (endpoint (j , t) ∷_) (extract (suc n)) (C.cuts n x))
     ∙ cong (map (endpoint (j , t) ∷_)) (theorem n x))
  where attach = λ z → T.append 2 n z x
