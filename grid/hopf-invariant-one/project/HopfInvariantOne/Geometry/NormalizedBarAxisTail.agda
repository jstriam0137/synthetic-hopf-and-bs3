{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedBarAxisTail where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.FinData.Base as F
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Ax
import HopfInvariantOne.Geometry.GradedActualBarCup as Axes
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Basis
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

module At (range : G.Cutoffs) (n d : ℕ) (v : Axes.In.At.I range (suc n) d) where
  private
    profile = v .fst
    words = v .snd
    degrees = λ (u : F.Fin n) → profile .fst (F.suc u)
  e = suc (profile .fst F.zero)
  t = Weight.sumFin n (λ u → suc (degrees u))
  degree : e + t ≡ d
  degree = profile .snd
  private module R = G.In.At range n t using (module Sum; lists)
  tail : Bar.In.B range t n .fst
  tail = R.Sum.basis (degrees , refl) .fst (Ax.axis (R.lists (degrees , refl)) (words .snd))
  leading : Op.Operations e .fst
  leading = Basis.word e (words .fst)
