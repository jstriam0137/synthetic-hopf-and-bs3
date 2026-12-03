{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangSingleColumnVanishes where

-- A cut row which reads one on every basis element of a tridegree
-- with at most one index makes its actual May E₂ quotient vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Relation.Nullary using (yes)
import HopfInvariantOne.Algebra.ScalarSingletonSupport as One
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Rows
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page
import HopfInvariantOne.Algebra.ScalarCycleQuotientBound as Quot

module At (d p : ℕ) (pr : E.Arrow → Maybe E.Arrow) (probe : P.Four) where
  private
    k = suc p
    module M = Tri.Construction d k 2
    module Q = Page.InDegree.Page d k 1
    module R = Rows.Construction d p 2 pr probe
  module WithRow (unique : isProp M.Index) (nonzero : (i : M.Index) → R.energy i ≡ true) where
    private
      module V = One.Construction M.Index (λ i j → yes (unique i j)) M.finite
      module S = V.Selection (λ _ → true) (λ i j _ _ → unique i j)
      module T = R.WithTable (λ _ → true) nonzero
      cycles-zero : (z : Q.Cycles .fst) → z ≡ Q.Zg.0g
      cycles-zero z = Q.cycle≡ (sym (secEq (M.equivalence .fst) (z .fst))
        ∙ cong (M.equivalence .fst .fst) (V.ext coordinates (AbGroupStr.0g (M.Basis.Total .snd)) values)
        ∙ IsGroupHom.pres1 (M.equivalence .snd))
        where
        coordinates = invEq (M.equivalence .fst) (z .fst)
        values : (i : M.Index) → V.point i .fst coordinates ≡ V.point i .fst (AbGroupStr.0g (M.Basis.Total .snd))
        values i = S.at-selected i refl coordinates ∙ T.on-cycle (z .fst) (z .snd) ∙ sym (IsGroupHom.pres1 (V.point i .snd))
    vanish : (x : Q.Homology .fst) → x ≡ Q.Hg.0g
    vanish = Quot.Construction.quotient-zero (Page.InDegree.complex d k 1) cycles-zero
