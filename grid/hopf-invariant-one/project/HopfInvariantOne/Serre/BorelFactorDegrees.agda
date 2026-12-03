{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelFactorDegrees where

-- A factor with |X|=b has (p,q)(X^εY^a)=(a(b+1), εb).
-- All five actual factor maps are homogeneous at the required shifts.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; +-comm)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.Int as Z using (pos; -_; pos+)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Serre.BorelFactor as F
import HopfInvariantOne.Serre.BorelFiniteTensor as M
import HopfInvariantOne.Serre.BorelSplitComplex as Split
import HopfInvariantOne.Serre.BorelTensorBasis as Basis
open import HopfInvariantOne.Serre.BorelGrading
open import HopfInvariantOne.Comparison.SpectralSequence using (Bidegree)

module Γ = AbGroupStr (AbDirProd ℤAbGroup ℤAbGroup .snd)

δ : ℕ → Bidegree
δ b = pos (suc b) , (- pos b)
shift : Bidegree → Bidegree → Bidegree
shift s c = c ⊞ s
same : Bidegree → Bidegree
same c = c
reverse-shift : ∀ x y d → y ≡ x ⊞ d → x ≡ y ⊞ opposite d
reverse-shift x y d p = sym (Γ.+IdR x) ∙ cong (x ⊞_) (sym (Γ.+InvR d))
  ∙ Γ.+Assoc x d (opposite d) ∙ cong (_⊞ opposite d) (sym p)

scalar : Grading M.S
scalar .Grading.based = Basis.singleton
scalar .Grading.degree tt = origin
live : ℕ → Grading F.M.Group
live b .Grading.based = Basis.Factor.live
live b .Grading.degree (a , false) = pos (a · suc b) , pos 0
live b .Grading.degree (a , true) = pos (a · suc b) , pos b
at : ∀ t a → ℕ → Grading (M.Factor t a)
at zero a b = live b
at (suc t) zero b = scalar
at (suc t) (suc a) b = at t a b

record Degrees {A B} (R : Split.Retraction A B)
  (G : Grading A) (N : Grading B) (s : Bidegree) : Type₀ where
  private module P = Split.Retraction R
  private module C = TC.Contracted P.complex
  field
    d : Between.OnWords G G C.differential (shift s)
    h : Between.OnWords G G C.homotopy (shift (opposite s))
    rd : Between.OnWords G N P.read same
    inc : Between.OnWords N G P.include same
    proj : Between.OnWords G G C.projection same

private
  zero-at : ∀ {A} (G : Grading A) c {x} → x ≡ AbGroupStr.0g (A .snd) → Grading.In.Supports G c x
  zero-at G c p = subst (Grading.In.Supports G c) (sym p) (Grading.In.zero-term' G c)
  identity-on : ∀ {A} (G : Grading A) → Between.OnWords G G idGroupHom same
  identity-on G i = Grading.In.one G _ i refl
  idle : ∀ {A} (G : Grading A) double s → Degrees (Split.Idle.result A double) G G s
  idle G double s .Degrees.d i = Grading.In.zero-term' G _
  idle G double s .Degrees.h i = Grading.In.zero-term' G _
  idle G double s .Degrees.rd = identity-on G
  idle G double s .Degrees.inc = identity-on G
  idle G double s .Degrees.proj = identity-on G

column-step : ∀ a b → pos (suc a · suc b) ≡ pos (a · suc b) Z.+ pos (suc b)
column-step a b = cong pos (+-comm (suc b) (a · suc b)) ∙ pos+ (a · suc b) (suc b)
step : ∀ a b → Grading.degree (live b) (suc a , false)
  ≡ Grading.degree (live b) (a , true) ⊞ δ b
step a b = ΣPathP (column-step a b , sym (AbGroupStr.+InvR (ℤAbGroup .snd) (pos b)))

module Active (b : ℕ) where
  private module X = Grading (live b)
  private module Y = Grading scalar
  proof : Degrees (M.factor-step 0 0) (live b) scalar (δ b)
  proof .Degrees.d (a , false) = zero-at (live b) _ (F.d-polynomial a true)
  proof .Degrees.d (a , true) = subst (X.In.Supports _) (sym (F.d-exterior a true))
    (X.In.one _ (suc a , false) (step a b))
  proof .Degrees.h (zero , false) = zero-at (live b) _ (F.h-constant true)
  proof .Degrees.h (suc a , false) = subst (X.In.Supports _) (sym (F.h-polynomial a true))
    (X.In.one _ (a , true) (reverse-shift (X.degree (a , true)) (X.degree (suc a , false)) (δ b) (step a b)))
  proof .Degrees.h (a , true) = zero-at (live b) _ (F.h-exterior a true)
  proof .Degrees.rd (zero , false) = Y.In.one _ tt refl
  proof .Degrees.rd (zero , true) = Y.In.zero-term' _
  proof .Degrees.rd (suc a , flag) = zero-at scalar _ (read-expired a flag)
    where
    read-expired : ∀ a flag → F.M.augmentation .fst (F.monomial (suc a) flag true) ≡ false
    read-expired a false = refl
    read-expired a true = refl
  proof .Degrees.inc tt = X.In.one _ (0 , false) refl
  proof .Degrees.proj (zero , false) = X.In.one _ (0 , false) refl
  proof .Degrees.proj (zero , true) = zero-at (live b) _ (IsGroupHom.pres1 (F.M.unit .snd))
  proof .Degrees.proj (suc a , false) = X.In.zero-term' _
  proof .Degrees.proj (suc a , true) = X.In.zero-term' _

factor : ∀ t a b height → (t ≡ a → b ≡ height)
  → Degrees (M.factor-step t a) (at t a b) (at (suc t) a b) (δ height)
factor zero zero b height eq = subst (λ j → Degrees (M.factor-step 0 0) (live b) scalar (δ j)) (eq refl) (Active.proof b)
factor zero (suc a) b height eq = idle (live b) F.M.double-zero (δ height)
factor (suc t) zero b height eq = idle scalar _ (δ height)
factor (suc t) (suc a) b height eq = factor t a b height (λ p → eq (cong suc p))
