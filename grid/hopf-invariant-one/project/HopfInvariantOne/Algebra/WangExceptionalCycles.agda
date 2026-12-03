{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangExceptionalCycles where

-- The three computed rows of the actual May d₁ exhaust the source
-- coordinates. Hence the entire E₂ group vanishes at weight 4k−7.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.FinSet using (isFinSet; isFinSet→Discrete)
open import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Discrete)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms

import HopfInvariantOne.Algebra.WangExceptionalWeight as Weight
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cuts
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Families
import HopfInvariantOne.Algebra.WangThirdOriginalOrder as Order
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Rows
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.ScalarSingletonSupport as One
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page
import HopfInvariantOne.Algebra.ScalarCycleQuotientBound as Quot

private
  four : ℕ → ℕ
  four r = (r + r) + (r + r)
  self : (a : Cuts.Column) → Cuts.diagonal a a ≡ true
  self Cuts.first = refl
  self Cuts.second = refl
  self Cuts.third = refl
  same : (a b : Cuts.Column) → Cuts.diagonal a b ≡ true → b ≡ a
  same Cuts.first Cuts.first _ = refl
  same Cuts.second Cuts.second _ = refl
  same Cuts.third Cuts.third _ = refl
  same Cuts.first Cuts.second e = Empty.rec (false≢true e)
  same Cuts.first Cuts.third e = Empty.rec (false≢true e)
  same Cuts.second Cuts.first e = Empty.rec (false≢true e)
  same Cuts.second Cuts.third e = Empty.rec (false≢true e)
  same Cuts.third Cuts.first e = Empty.rec (false≢true e)
  same Cuts.third Cuts.second e = Empty.rec (false≢true e)

module At (d r : ℕ) (degree : d ≡ Families.At.d (suc r)) where
  private
    p = 11 + four r
    k = suc p
    module A = Families.At (suc r)
    module I = Weight.At d r degree
    module M = Tri.Construction d k 2
    module O = Order.At d (suc r) k degree
    module Row (q : Cuts.Column) = Rows.Construction d p 2 (E.Gap.project 4 r) (Cuts.probe q)
    module C = Cuts.At r
    module Q = Page.InDegree.Page d k 1
    common : (a : Cuts.Column) → A.edges (I.label a) ≡ Cuts.edges r a
    common Cuts.first = refl
    common Cuts.second = refl
    common Cuts.third = refl
    flag : Cuts.Column → M.Index → Bool
    flag q i = Cuts.diagonal q (I.column i)

    table : (q : Cuts.Column) (i : M.Index) → Row.energy q i ≡ flag q i
    table q i = cong (λ z → P.parity (C.read (Cuts.probe q)) (E.cuts (Cuts.asList z)))
      (placement .snd ∙ cong (R.order (placement .fst)) (cong A.edges (I.classify i .snd) ∙ common (I.column i)))
      ∙ C.minor q (I.column i) (placement .fst)
      where placement = O.ordered i

    module Tests (q : Cuts.Column) = Row.WithTable q (flag q) (table q)

    abstract
      finite : isFinSet M.Index
      finite = M.finite
      disc : Discrete M.Index
      disc = isFinSet→Discrete finite
    module V = One.Construction M.Index disc finite
    unique : (q : Cuts.Column) (i j : M.Index) → flag q i ≡ true → flag q j ≡ true → i ≡ j
    unique q i j fi fj = I.injective i j (same q (I.column i) fi ∙ sym (same q (I.column j) fj))
    module Selected (q : Cuts.Column) = V.Selection (flag q) (unique q)

    cycle-zero : (z : Q.Cycles .fst) → z ≡ Q.Zg.0g
    cycle-zero z = Q.cycle≡ (sym (secEq (M.equivalence .fst) (z .fst))
      ∙ cong (M.equivalence .fst .fst) (V.ext coordinates (AbGroupStr.0g (M.Basis.Total .snd)) values)
      ∙ IsGroupHom.pres1 (M.equivalence .snd))
      where
      coordinates = invEq (M.equivalence .fst) (z .fst)
      values : (i : M.Index) → V.point i .fst coordinates ≡ V.point i .fst (AbGroupStr.0g (M.Basis.Total .snd))
      values i = Selected.at-selected (I.column i) i (self (I.column i)) coordinates
        ∙ Tests.on-cycle (I.column i) (z .fst) (z .snd) ∙ sym (IsGroupHom.pres1 (V.point i .snd))

  vanish : (x : Q.Homology .fst) → x ≡ Q.Hg.0g
  vanish = Quot.Construction.quotient-zero (Page.InDegree.complex d k 1) cycle-zero
