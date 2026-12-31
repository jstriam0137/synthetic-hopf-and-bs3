{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdjointBoundaryAction where

-- Exactness for the boundary action, transported from the strict fibre to an
-- arbitrary basepoint path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import SuspendedClasses using (pointed)
import HigherStems.Toda as Toda
import AdditiveAdjunction

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Morphisms using (isInIm)

import TodaFibreBoundary as B

module On (n : ℕ) {X Y : Pointed₀} (i : X →∙ Y) where
  module A = AdditiveAdjunction.On.At Y n
  module L = π'LES i
  H = π'Gr (suc n) Y
  K = π'Gr n L.fib
  enter = L.A→B (suc n)
  act : typ L.fib → typ (Ω Y) → typ L.fib
  act (x , p) q = x , p ∙ sym q
  r : Ω Y →∙ L.fib
  r = act (pt L.fib) , cong (pt X ,_) (sym (rUnit (snd i)))
  δ : GroupHom H K
  δ = compGroupHom (GroupIso→GroupHom A.adj) (π'∘∙Hom n r)
  Exact = (x : fst H) → isInKer δ x → isInIm enter x

module Strict (n : ℕ) {X : Pointed₀} {D : Type₀} (b : typ X → D)
    (cn : isConnected 3 D) (cf : isConnectedFun 3 b) where
  module M = B.Strict n {X = X} b cn cf using (H; Y; exact; i; δ)
  module N = On n M.i using (Exact; δ)

  abstract
    same : (x : fst M.H) → fst N.δ x ≡ fst M.δ x
    same = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      pointed (cf (pt M.Y)) _ _ (funExt λ x → cong (pt X ,_) (sym (lUnit _)))
    exact : N.Exact
    exact x q = M.exact x (sym (same x) ∙ q)

abstract
  exact : (n : ℕ) {X Y : Pointed₀} (i : X →∙ Y)
        → isConnected 3 (typ Y) → isConnectedFun 3 (fst i) → On.Exact n i
  exact n {X} {D , y} (b , t) cn cf =
    J (λ z q → On.Exact n {X = X} {Y = D , z} (b , q))
      (Strict.exact n {X = X} b cn cf) t
