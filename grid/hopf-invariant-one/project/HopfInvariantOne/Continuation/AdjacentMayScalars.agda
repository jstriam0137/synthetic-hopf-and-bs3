{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentMayScalars where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as Words
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Point
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Continuation.AdjacentMayPairSupport as Support

import HopfInvariantOne.Continuation.AdjacentMayWords as WordsAt

module Split (X : AbGroup ℓ-zero) (equivalence : AbGroupEquiv AC.Scalars X)
  (v : X .fst) (generator : equivalence .fst .fst true ≡ v) where
  alternatives : (x : X .fst) → (x ≡ AbGroupStr.0g (X .snd)) ⊎ (x ≡ v)
  alternatives x = classify (invEq (equivalence .fst) x) (secEq (equivalence .fst) x)
    where
    classify : (b : Bool) → equivalence .fst .fst b ≡ x → (x ≡ AbGroupStr.0g (X .snd)) ⊎ (x ≡ v)
    classify false e = inl (sym e ∙ IsGroupHom.pres1 (equivalence .snd))
    classify true e = inr (sym e ∙ generator)
  nonzero-equal : (x y : X .fst) → (x ≡ AbGroupStr.0g (X .snd) → ⊥) → (y ≡ AbGroupStr.0g (X .snd) → ⊥) → x ≡ y
  nonzero-equal x y nx ny with alternatives x | alternatives y
  ... | inl a | _ = Empty.rec (nx a)
  ... | inr _ | inl b = Empty.rec (ny b)
  ... | inr a | inr b = a ∙ sym b

module Scalar (d p : ℕ) (uniq : isProp (Tri.Construction.Index d p 1)) (u : Ordered.Construction.Checked d p 1) where
  private
    module I = Tri.Construction d p 1
    module O = Ordered.Construction d p 1
    module G = May.InDegree.Associated.Cohomology.Hg d (suc p) 1
    Carrier = May.InDegree.Associated.FirstPagePositive d (suc p) 1 .fst
    index : isContr I.Index
    index = O.numeric u , uniq (O.numeric u)
  equivalence : AbGroupEquiv AC.Scalars (May.InDegree.Associated.FirstPagePositive d (suc p) 1)
  equivalence = compGroupEquiv (Point.Construction.Point.equiv I.Index AC.Scalars index) I.equivalence
  generator : equivalence .fst .fst true ≡ O.class u
  generator = O.on-ordered u
  open Split (May.InDegree.Associated.FirstPagePositive d (suc p) 1) equivalence (O.class u) generator public

module At (m : ℕ) where
  open WordsAt.At m public
  module WeightTwo = Scalar d 1 (Support.Unique.index-is-prop d m refl 1) Lower.checked
  module WeightSix = Scalar d 5 (Support.Unique.index-is-prop d m refl 5) Upper.checked
