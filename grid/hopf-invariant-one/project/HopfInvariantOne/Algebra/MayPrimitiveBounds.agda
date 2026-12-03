{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayPrimitiveBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂

module InDegree (d : ℕ) where
  private module Q (p : ℕ) = E₂.InDegree.Page d p 1
  High Six Seven : Type₀
  High = (s : ℕ) (x : Q.Homology (7 + s) .fst) → x ≡ Q.Hg.0g (7 + s)
  Six = (x : Q.Homology 5 .fst) → x ≡ Q.Hg.0g 5
  Seven = (x y : Q.Homology 6 .fst) → ¬ (x ≡ Q.Hg.0g 6) → ¬ (y ≡ Q.Hg.0g 6) → x ≡ y
  Bounds = High × (Six × Seven)
