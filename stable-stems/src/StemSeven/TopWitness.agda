{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.TopWitness where

-- Every mod-two cohomology line has a unique nonzero element, hence
-- a unique group chart.  This removes mere existence before evaluating
-- a Steenrod square, without selecting any spherical fibre chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivEq)
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Fin.Base using (fone)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHom)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv≡)
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
open import HopfInvariantOne.ExactCouple.FiniteBaseGenerator using (module F2Line)
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW

open PlusBis

private
  module Compare (A : AbGroup ℓ-zero) (l r : AbGroupEquiv ℤ/2 A) where
    module L = F2Line l
    module R = F2Line r
    generator : L.generator ≡ R.generator
    generator with R.source-cases L.generator
    ... | inl p = Empty.rec (L.generator-nonzero p)
    ... | inr p = p

    unique : l ≡ r
    unique = GroupEquiv≡ {G = AbGroup→Group ℤ/2} {H = AbGroup→Group A} {f = l} {g = r}
      (equivEq (funExt (ℤ/2-elim (IsGroupHom.pres1 (snd l) ∙ sym (IsGroupHom.pres1 (snd r))) generator)))

  abstract
    unique-classes : (d : ℕ) (X : Type₀) → isProp (Thom.Classes d X)
    Thom.Classes.lower (unique-classes d X u v i) =
      Compare.unique (coHomGr d ℤ/2 X) (Thom.Classes.lower u) (Thom.Classes.lower v) i
    Thom.Classes.upper (unique-classes d X u v i) =
      Compare.unique (coHomGr (d +' d) ℤ/2 X) (Thom.Classes.upper u) (Thom.Classes.upper v) i
    Thom.Classes.cup-square (unique-classes d X u v i) =
      isProp→PathP {B = λ j → _⌣_ {G'' = ℤ/2Ring} (lo j) (lo j) ≡ hi j}
        (λ _ → ST.squash₂ _ _) (Thom.Classes.cup-square u) (Thom.Classes.cup-square v) i
      where
      lo : I → coHom d ℤ/2 X
      lo j = Compare.unique (coHomGr d ℤ/2 X) (Thom.Classes.lower u) (Thom.Classes.lower v) j .fst .fst fone
      hi : I → coHom (d +' d) ℤ/2 X
      hi j = Compare.unique (coHomGr (d +' d) ℤ/2 X) (Thom.Classes.upper u) (Thom.Classes.upper v) j .fst .fst fone

module On (C : Pointed₀) (k : ℕ) where
  private
    d = suc k
    abstract
      classes : PT.∥ Thom.Classes d (typ C) ∥₁ → Thom.Classes d (typ C)
      classes = PT.rec (unique-classes d (typ C)) (λ x → x)

  abstract
    witness : PT.∥ Thom.Classes (suc k) (typ C) ∥₁
      → SqW.Witness C (suc k) (suc k) ≤-refl
    witness c = Iter.unreduced C k d ≤-refl u
      (λ z → M.cup-square-nonzero (sym (SqH-top d ≤-refl u) ∙ z))
      where
      module M = Thom.Classes (classes c)
      u : coHom d ℤ/2 (typ C)
      u = M.lower .fst .fst fone
