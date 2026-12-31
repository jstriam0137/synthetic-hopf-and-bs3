{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFifthSurvivor where

-- The second parity coordinate survives the fifth suspension.
open import Cubical.Foundations.Prelude
import Cubical.Data.Sum.Base as Sum
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import FourteenOddDouble using (A₅; E₅)
import FourteenFifthKernelMark as Mark
import FourteenFifthKernel as K
import FifthFirstParity as Parity
open Sum using (_⊎_; inl; inr)

private
  module A = GroupStr (snd A₅)
  module X = GroupStr (snd Mark.Bit.group)

  abstract
    either : (x : fst Mark.Bit.group) → isInKer Mark.up x →
      ¬ (x ≡ X.1g) → fst x ≡ K.z
    either x p n = T.rec (A.is-set _ _) choose (K.kernel (fst x) p)
      where
      choose : (fst x ≡ A.1g) ⊎ (fst x ≡ K.z) → fst x ≡ K.z
      choose (inl t) = Empty.rec (n (kerGroup≡ Mark.Bit.scale t))
      choose (inr t) = t

abstract
  detected : fst Mark.mark ≡ K.z
  detected = either Mark.mark Mark.killed Mark.nonzero

  survivor : ¬ isInKer E₅ (fst Parity.second)
  survivor e = Parity.separate (kerGroup≡ Mark.Bit.scale
    (either Parity.second e Parity.nonzero ∙ sym detected))
