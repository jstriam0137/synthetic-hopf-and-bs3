{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryStable where

-- A single coordinate in the already computed ninth stem detects
-- η₅ u modulo η₅ ε₆. This avoids an unstable equality of James values.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; fzero≠fone)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import SuspendedEtaChain using (η₅)
open import MuClassification using (Candidate)
open import NineQuotient using (at-eleven)
open import NineProducts using (complex; sum; by-η)
open import NineSpectrumEta using (commute)
open import NineWhitehead using (agree; module W; module L)
open import SplitKernel using (a₁; a₂; Cube)
open import PrimaryEpsilon using (b; read)
open import PrimaryImage using (V)
open import PrimaryCosets using (Lifts)
import EighthClassification as Eight
import Epsilon as Low
import PrimaryReadout
import JamesTest
open IsGroupHom

stable = iterate 13 4 6
private
  module B = GroupStr (snd (ℤGroup/ 2))

import LowClassification as Lower

up = iterate 13 5 4

abstract
  -- Do the suspension comparison with a free variable before
  -- specializing to the closed low-dimensional generator.
  natural : (v : fst V) → fst stable (fst read v) ≡ fst by-η (fst up v)
  natural v = Post.natural 13 5 4 η₅ 6 v ∙ commute (fst up v)

  generator : fst up PrimaryEpsilon.ε₆ ≡ Low.ε
  generator = cong (fst (iterate 12 4 5)) (sym Lower.suspend-four)
    ∙ cong (fst (iterate 11 3 6)) (sym Lower.suspend-three)

  epsilon : fst stable b ≡ fst by-η Low.ε
  epsilon = natural PrimaryEpsilon.ε₆ ∙ cong (fst by-η) generator

  lifted : (u : fst V) → Lifts u → fst stable (fst read u) ≡ fst by-η Eight.ση
  lifted u p = natural u ∙ cong (fst by-η) (cong (fst W.E) p ∙ agree ∙ L.E-ση)

module Axis (G : Group₀) (e : GroupEquiv Cube G) where
  private
    module M = GroupStr (snd G)
    rev = invGroupEquiv e
  project : fst G → Fin 2
  project v = fst (fst (fst rev) v)
  abstract
    at : (v : fst Cube) → project (fst (fst e) v) ≡ fst v
    at v = cong fst (retEq (fst e) v)
    unit : project M.1g ≡ (0 , tt)
    unit = cong fst (pres1 (snd rev))
    one : (w : fst G) → fst (fst e) a₂ ≡ fst (fst e) a₁ M.· w → project w ≡ (1 , tt)
    one w t = GroupTheory.·CancelL (ℤGroup/ 2) (1 , tt) {project w} {(1 , tt)}
      (cong (B._· project w) (sym (at a₁))
        ∙ sym (cong fst (pres· (snd rev) (fst (fst e) a₁) w))
        ∙ cong project (sym t) ∙ at a₂)

  module From (Y : Group₀) (f : GroupHom Y G) (a : fst Y)
              (ae : fst f a ≡ fst (fst e) a₂) where
    private module Y = GroupStr (snd Y)
    bit : fst Y → Fin 2
    bit x = project (fst f x)

    abstract
      zero : bit Y.1g ≡ (0 , tt)
      zero = cong project (pres1 (snd f)) ∙ unit

      other : bit a ≡ (0 , tt)
      other = cong project ae ∙ at a₂

      avoid : (x w : fst Y) → fst (fst e) a₂ ≡ fst (fst e) a₁ M.· fst f w →
        bit x ≡ bit w → (¬ (x ≡ Y.1g)) × (¬ (x ≡ a))
      avoid x w t p =
        (λ q → fzero≠fone {k = 0} (sym zero ∙ cong bit (sym q) ∙ p ∙ one (fst f w) t)) ,
        (λ q → fzero≠fone {k = 0} (sym other ∙ cong bit (sym q) ∙ p ∙ one (fst f w) t))

module At (c : Candidate) where
  private
    module A = GroupStr (snd (Stem.G 9 0))
    e = at-eleven c
    abstract
      low : fst stable b ≡ fst (fst e) a₂
      low = epsilon ∙ sym (complex c)
      high : (u : fst V) → Lifts u →
        fst (fst e) a₂ ≡ fst (fst e) a₁ A.· fst stable (fst read u)
      high u p = sum c ∙ cong (fst (fst e) a₁ A.·_) (sym (lifted u p))

  module P = Axis.From (Stem.G 9 0) e (π'Gr 13 (S₊∙ 5)) stable b low
  open P public using (bit; zero; other)
  module On (u : fst V) (r : Lifts u) (h : JamesTest.James) (p : JamesTest.Agreement h) where
    module R = PrimaryReadout.At c u r
    module D = R.Detect h p
    x = fst D.J.H R.x
    Comparison = bit x ≡ bit (fst read u)
    abstract
      survives : Comparison → R.Survives
      survives t = D.survives (P.avoid x (fst read u) (high u r) t)
