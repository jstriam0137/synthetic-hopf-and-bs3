{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayRectangularDifferential where

-- The cochain equivalences are a chain map between the independently
-- constructed finite exterior bar block and actual normalized May
-- associated-graded complexes, in all positive May weights and all
-- internal degrees and cochain arities.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.SelectedCoordinates as Check
import HopfInvariantOne.Algebra.RectangularBarBlocks as Block
import HopfInvariantOne.Algebra.RectangularBarSupport as Support
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Finite
import HopfInvariantOne.Algebra.RectangularDifferentialMatrix as Matrix
import HopfInvariantOne.Algebra.RectangularBidegreeIndices as Id
import HopfInvariantOne.Algebra.MayRectangularCochains as Cochain
import HopfInvariantOne.Algebra.MayRectangularReadings as Reading
import HopfInvariantOne.Algebra.MayBigradedCoefficients as Coeff
import HopfInvariantOne.Algebra.MayBigraded as May

module Construction (d p : ℕ) where
  private
    k = suc p
    tag = Id.tag d k
    size = d · d
    E = Cochain.Construction.equivalence d p

  square : (q : ℕ) (x : Cochain.Construction.Bar d p q .fst)
    → E (suc q) .fst .fst (Block.Construction.d d d tag q .fst x)
      ≡ May.InDegree.Associated.d d k q .fst (E q .fst .fst x)
  square q = Check.Construction.basis-agreement (Support.Construction.Word d d q)
    (Finite.Construction.normal-discrete size q) (Finite.Construction.normal-finite size q) (Id.Construction.keep d k q)
    (compGroupHom (Block.Construction.d d d tag q) (GroupEquiv→GroupHom (E (suc q))))
    (compGroupHom (GroupEquiv→GroupHom (E q)) (May.InDegree.Associated.d d k q))
    (λ w → Reading.Construction.separates d p (suc q) _ _ (λ v →
      Reading.Construction.reads d p (suc q) v
        (Block.Construction.d d d tag q .fst (Id.Construction.Selected.toSubset d k q .fst
          (Id.Construction.Selected.Basis.basis d k q w .fst true)))
      ∙ sym (Matrix.Construction.raw-differential d d q (w .fst) (v .fst)
        (Id.Construction.encode d k (suc q) v .snd .snd .snd ∙ sym (Id.Construction.encode d k q w .snd .snd .snd)
          ∙ Matrix.Construction.level-exact d d q (w .fst)))
      ∙ sym (Coeff.InWeight.differential-coefficient d p q (Id.Construction.encode d k q w) (Id.Construction.encode d k (suc q) v))
      ∙ cong (λ z → Reading.Construction.coefficient d p (suc q) v .fst (May.InDegree.Associated.d d k q .fst z))
        (sym (Cochain.Construction.on-word d p q w))))

  chainMap : (q : ℕ) → HC.ChainMap (Block.Construction.complex d d tag q) (May.InDegree.Associated.complex d k q)
  chainMap q .HC.ChainMap.onIncoming = GroupEquiv→GroupHom (E q)
  chainMap q .HC.ChainMap.onMiddle = GroupEquiv→GroupHom (E (suc q))
  chainMap q .HC.ChainMap.onOutgoing = GroupEquiv→GroupHom (E (suc (suc q)))
  chainMap q .HC.ChainMap.incoming-square = square q
  chainMap q .HC.ChainMap.outgoing-square = square (suc q)
