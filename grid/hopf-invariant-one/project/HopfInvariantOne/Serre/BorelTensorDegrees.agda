{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelTensorDegrees where

-- Tensor the five bidegree calculations; both terms in the Leibniz
-- differential have exactly the common Serre shift. The total homotopy
-- shifts in the opposite direction even on mixed tensors.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.TensorProduct
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Serre.BorelFactor as F
import HopfInvariantOne.Serre.BorelFiniteTensor as M
import HopfInvariantOne.Serre.BorelSplitComplex as Split
open import HopfInvariantOne.Serre.BorelGrading
open import HopfInvariantOne.Serre.BorelFactorDegrees using (Degrees; same; δ; shift; at; scalar; factor)
open import HopfInvariantOne.Comparison.SpectralSequence using (Bidegree)

private
  identity : ∀ {A} (G : Grading A) → Between.OnWords G G idGroupHom same
  identity G i = Grading.In.one G _ i refl
  no-move : ∀ p q → same p ⊞ same q ≡ same (p ⊞ q)
  no-move p q = refl

module Pair {A A' B B' : AbGroup ℓ-zero} {L : Split.Retraction A A'} {R : Split.Retraction B B'}
  {LA : Grading A} {LN : Grading A'} {RA : Grading B} {RN : Grading B'} {s : Bidegree}
  (left : Degrees L LA LN s) (right : Degrees R RA RN s) where
  private module L = Split.Retraction L
  private module R = Split.Retraction R
  private module C = TC.Contracted L.complex
  private module D = TC.Contracted R.complex
  private module X = Degrees left
  private module Y = Degrees right
  private module G = Grading (Tensor LA RA)
  result : Degrees (Split.Tensor.result L R) (Tensor LA RA) (Tensor LN RN) s
  result .Degrees.d i = G.In.join _
    (tensor-move LA LA RA RA C.differential idGroupHom (shift s) same (shift s)
      (λ a b → left-interchange a b s) X.d (identity RA) i)
    (tensor-move LA LA RA RA idGroupHom D.differential same (shift s) (shift s)
      (λ a b → right-interchange a b s) (identity LA) Y.d i)
  result .Degrees.h i = G.In.join _
    (tensor-move LA LA RA RA C.homotopy idGroupHom (shift (opposite s)) same (shift (opposite s))
      (λ a b → left-interchange a b (opposite s)) X.h (identity RA) i)
    (tensor-move LA LA RA RA C.projection D.homotopy same (shift (opposite s)) (shift (opposite s))
      (λ a b → right-interchange a b (opposite s)) X.proj Y.h i)
  result .Degrees.rd = tensor-move LA LN RA RN L.read R.read same same same no-move X.rd Y.rd
  result .Degrees.inc = tensor-move LN LA RN RA L.include R.include same same same no-move X.inc Y.inc
  result .Degrees.proj = tensor-move LA LA RA RA C.projection D.projection same same same no-move X.proj Y.proj

grade : ∀ t as → Grading (M.Stage t as)
grade t [] = scalar
grade t (a ∷ as) = Tensor (at t a (suc a)) (grade t as)
all : ∀ t as → Degrees (M.passage t as) (grade t as) (grade (suc t) as) (δ (suc t))
all t [] .Degrees.d _ = Grading.In.zero-term' scalar _
all t [] .Degrees.h _ = Grading.In.zero-term' scalar _
all t [] .Degrees.rd = identity scalar
all t [] .Degrees.inc = identity scalar
all t [] .Degrees.proj = identity scalar
all t (a ∷ as) = Pair.result {L = M.factor-step t a} {R = M.passage t as}
  {LA = at t a (suc a)} {LN = at (suc t) a (suc a)}
  {RA = grade t as} {RN = grade (suc t) as} {s = δ (suc t)}
  (factor t a (suc a) (suc t) (λ p → cong suc (sym p))) (all t as)
