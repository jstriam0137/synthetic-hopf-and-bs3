{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayEndpointBasisRows where

-- Compute an actual differential row on all numerical basis vectors
-- and extend the calculation to arbitrary vectors by additivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as O
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayEndpointProbeReads as Reads
import HopfInvariantOne.Algebra.MayEndpointBoundaryProbes as B
import HopfInvariantOne.Algebra.ScalarBasisRead as L

module Construction (d p n : ℕ) (proj : E.Arrow → Maybe E.Arrow) (probe : P.Four) where
  private
    k = suc p
    u = suc n
    module Source = Tri.Construction d k n
    module M = O.Construction d k n
    module Box = W.Rectangle d d
  module R = Reads.Construction d p u proj probe
  d₁ = D.InDegree.d₁ d k n
  actual : AbGroupHom Source.Basis.Total AC.Scalars
  actual = compGroupHom (GroupEquiv→GroupHom Source.equivalence) (compGroupHom d₁ R.read)
  energy : Source.Index → Bool
  energy i = P.parity (P.Pullback.apply proj probe) (E.cuts (X.extract u (Box.expand u (M.canonical i .fst))))
  abstract
    basis : (i : Source.Index) → actual .fst (Source.Basis.basis i .fst true) ≡ energy i
    basis i = cong (λ z → R.read .fst (d₁ .fst z)) (M.on-canonical i)
      ∙ B.Construction.on-column d p n proj probe (M.canonical i)
  module WithTable (f : Source.Index → Bool) (rows : (i : Source.Index) → energy i ≡ f i) where
    module Read = L.Construction Source.Index f
    abstract
      intertwines : (x : Source.Basis.Total .fst) → actual .fst x ≡ Read.read .fst x
      intertwines = Source.Basis.hom-agreement AC.Scalars actual Read.read on-scalar
        where
        on-scalar : (i : Source.Index) (b : Bool) →
          actual .fst (Source.Basis.basis i .fst b) ≡ Read.read .fst (Source.Basis.basis i .fst b)
        on-scalar i true = basis i ∙ rows i ∙ sym (Read.on-basis i)
        on-scalar i false = cong (actual .fst) (IsGroupHom.pres1 (Source.Basis.basis i .snd))
          ∙ IsGroupHom.pres1 (actual .snd) ∙ sym (IsGroupHom.pres1 (Read.read .snd))
          ∙ cong (Read.read .fst) (sym (IsGroupHom.pres1 (Source.Basis.basis i .snd)))

      on-cycle : (x : May.InDegree.Associated.FirstPagePositive d (suc k) n .fst)
        → d₁ .fst x ≡ AbGroupStr.0g (May.InDegree.Associated.FirstPagePositive d k u .snd)
        → Read.read .fst (invEq (Source.equivalence .fst) x) ≡ false
      on-cycle x h = sym (intertwines (invEq (Source.equivalence .fst) x))
        ∙ cong (λ y → R.read .fst (d₁ .fst y)) (secEq (Source.equivalence .fst) x)
        ∙ cong (R.read .fst) h ∙ IsGroupHom.pres1 (R.read .snd)
