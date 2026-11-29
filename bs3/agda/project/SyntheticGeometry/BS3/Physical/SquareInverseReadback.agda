{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SquareInverseReadback where

-- The retained composite square equivalence has the specified trivial
-- inverse-point reading at both sets of original join endpoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.SquareSubdivision as S

module Subdivision (A B : Type) where
  module Square = S.Subdivision A B using (equivalence)
  abstract
    left-retraction : (a : A) → retEq Square.equivalence (G.vertex (inr (inl a))) ≡ refl
    left-retraction a = invEq (congEquiv (congEquiv Square.equivalence))
      (sym (commPathIsEq (Square.equivalence .snd) (G.vertex (inr (inl a)))) ∙ sym (rUnit refl))
    right-retraction : (b : B) → retEq Square.equivalence (G.vertex (inr (inr b))) ≡ refl
    right-retraction b = invEq (congEquiv (congEquiv Square.equivalence))
      (sym (commPathIsEq (Square.equivalence .snd) (G.vertex (inr (inr b)))) ∙ sym (rUnit refl))
