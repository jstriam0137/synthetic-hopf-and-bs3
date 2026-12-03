{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedOperationWordFacesAndCup where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (Bool; _and_)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as Cup
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sums
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.StableNormalizedMilnorBarTerms as Terms
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Words
import HopfInvariantOne.Geometry.StableMilnorBarTestRestriction as On
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Faces
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Product

module Value (ss : L.List A.Slot) (ws : Words.Words ss) (d : ℕ) where
  module T = Terms.At ss using (module P; comparison)
  value : BG.N d (L.length ss) .fst → Bool
  value z = T.comparison .fst .fst (T.P.B.Selected.project .fst (z .fst .fst)) .fst (A.pure ss (Words.input ss ws))
  agrees : ∀ z → value z ≡ Words.Read.χ ss ws .fst (z .fst .fst)
  agrees = On.At.agrees ss ws d

module Differential (u : A.Slot) (ss : L.List A.Slot) (ws : Words.Words (u L.∷ ss)) (d : ℕ) where
  n = L.length ss
  slots = u L.∷ ss
  module E = Faces.At (Words.size slots ws) using (pull; module Read)
  blocks = Words.blocks slots ws
  module R = E.Read (Words.grade slots ws) using (normalized; reader)
  trace : (z : BG.N d n .fst) →
    Value.value slots ws d (BG.d d n .fst z) ≡ Sums.Summation.sumFin Scalars (suc (suc n))
      (λ i → R.reader (E.pull i blocks) .fst (z .fst .fst))
  trace z = Value.agrees slots ws d (BG.d d n .fst z) ∙ R.normalized n blocks (z .fst)

module Multiplication (ss ts : L.List A.Slot) (ws : Words.Words ss) (vs : Words.Words ts) (d e : ℕ) where
  p = Words.size ss ws
  q = Words.size ts vs
  a = L.length ss
  b = L.length ts
  module Embed = Product.At.Product p q a b (Words.blocks ss ws) (Words.blocks ts vs) using (blocks; normalized)
  module R = Faces.At.Read (p + q) (Words.grade ss ws V.++ Words.grade ts vs)
  cup : (x : BG.N d a .fst) (y : BG.N e b .fst) →
    R.reader Embed.blocks .fst (Cup.product a b (x .fst) (y .fst) .fst)
      ≡ Value.value ss ws d x and Value.value ts vs e y
  cup x y = Embed.normalized (Words.grade ss ws) (Words.grade ts vs) (x .fst) (y .fst)
    ∙ sym (cong₂ _and_ (Value.agrees ss ws d x) (Value.agrees ts vs e y))
