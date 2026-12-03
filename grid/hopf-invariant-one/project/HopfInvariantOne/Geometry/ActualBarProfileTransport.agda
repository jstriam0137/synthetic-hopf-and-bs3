{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualBarProfileTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar

module At (range : G.Cutoffs) (n : ℕ) where
  module S (d : ℕ) = G.In.At range n d using (Bar; lists; module P; module Sum)
  move : {d e : ℕ} (p : d ≡ e) (q : S.P.Profile d) (x : Bar.Bar (S.lists d q) .fst) →
    subst (λ k → S.Bar k .fst) p (S.Sum.basis d q .fst x)
    ≡ S.Sum.basis e (q .fst , q .snd ∙ p) .fst x
  move {d} p q x = J (λ e p → subst (λ k → S.Bar k .fst) p (S.Sum.basis d q .fst x)
    ≡ S.Sum.basis e (q .fst , q .snd ∙ p) .fst x)
    (substRefl (S.Sum.basis d q .fst x) ∙ cong (λ a → S.Sum.basis d (q .fst , a) .fst x) (rUnit (q .snd))) p
