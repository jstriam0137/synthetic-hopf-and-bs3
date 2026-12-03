{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayQuotientCoefficients where

-- An actual coefficient of exact weight p descends to the actual
-- associated-graded quotient in weight p, and evaluates each quotient
-- representative by its original polynomial coefficient. The same
-- computation holds on the normalized exact-weight quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialSelection as Selector
import HopfInvariantOne.Algebra.PolynomialCoefficients as Coefficients
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayAssociatedGraded as Gr
import HopfInvariantOne.Algebra.MayWeightSlices as Slices
import HopfInvariantOne.Algebra.MayNormalizedFiltration as NF
import HopfInvariantOne.Algebra.MayNormalizedGraded as NG
import HopfInvariantOne.Algebra.MayNormalizedBasis as NB

module Selection (I : Type₀) (discrete : Discrete I) where
  module S = Selector.Construction I
  module C = Coefficients.Construction I discrete
  private module P = S.Presentation

  included : (keep : P.Monomial → Bool) (m : P.Monomial) → keep m ≡ true
    → (x : P.Coefficients .fst) → C.projection m .fst (S.S.select keep .fst x) ≡ C.projection m .fst x
  included keep m chosen = S.S.hom-agreement (CommRing→AbGroup BoolCR)
    (compGroupHom (S.S.select keep) (C.projection m)) (C.projection m) each
    where
    each : (k : P.Monomial) (a : Bool)
      → C.projection m .fst (S.S.select keep .fst (P.base k a)) ≡ C.projection m .fst (P.base k a)
    each k a = cases (keep k) refl
      where
      cases : (v : Bool) → keep k ≡ v
        → C.projection m .fst (S.S.select keep .fst (P.base k a)) ≡ C.projection m .fst (P.base k a)
      cases true p = cong (C.projection m .fst) (S.S.select-included keep k a p)
      cases false p = cong (C.projection m .fst) (S.S.select-excluded keep k a p)
        ∙ IsGroupHom.pres1 (C.projection m .snd)
        ∙ sym (C.Projection.πₖ-0g a (λ eq → false≢true (sym p ∙ cong keep (sym eq) ∙ chosen)))

  polynomial-included : (keep : P.Monomial → Bool) (m : P.Monomial) → keep m ≡ true
    → (x : CP.PolynomialRing I .fst)
    → C.coefficient m (S.select keep .fst x) ≡ C.coefficient m x
  polynomial-included keep m chosen x = cong (C.projection m .fst) (P.encode-decode (S.S.select keep .fst (P.encode .fst x)))
    ∙ included keep m chosen (P.encode .fst x)

module At (n : ℕ) where
  module F = Filtration.Construction n
  module C = Coefficients.Construction F.W.Variable F.W.variable-discrete
  private module Sel = Selection F.W.Variable F.W.variable-discrete

  read : (p : ℕ) (m : F.W.M.Monomial) → F.W.weight m ≡ p
    → AbGroupHom (Gr.Gr p n) (CommRing→AbGroup BoolCR)
  read zero m weight = compGroupHom
    (compGroupHom (Slices.Zero.Result.quotientProjectHom n) (F.Level.inclusion 0)) (C.coefficient-hom m)
  read (suc p) m weight = compGroupHom
    (compGroupHom (Slices.Positive.toSlice p n) (Slices.Positive.B.High.inclusion p n)) (C.coefficient-hom m)

  on-class : (p : ℕ) (m : F.W.M.Monomial) (weight : F.W.weight m ≡ p) (x : F.Filtered p .fst)
    → read p m weight .fst (Gr.Quotient.class p n x) ≡ C.coefficient m (x .fst)
  on-class zero m weight x = refl
  on-class (suc p) m weight x = Sel.polynomial-included (Slices.Positive.exact p n) m
    (Slices.Positive.exact-complete p n m weight) (x .fst)

  normalized-on-class : (p : ℕ) (m : F.W.M.Monomial) (weight : F.W.weight m ≡ suc p) (x : NF.Filtered (suc p) n .fst)
    → NB.Positive.coefficient p n m .fst (NG.Quotient.class (suc p) n x) ≡ C.coefficient m (x .fst .fst)
  normalized-on-class p m weight x = Sel.polynomial-included (Slices.Positive.exact p n) m
    (Slices.Positive.exact-complete p n m weight) (x .fst .fst)
