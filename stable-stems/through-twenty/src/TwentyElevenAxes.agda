{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyElevenAxes where

-- The two surviving ninth-stem coordinates under P₁₂ lie in the
-- kernel of H₁₂. Desuspending them through the injection E₁₁
-- produces the entire binary kernel of the double suspension.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module PullbackAxes where
  -- Independent generators in the kernel of a quotient lift
  -- uniquely through the inclusion in a short exact sequence.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  import ExactCyclicLift
  open IsGroupHom

  module Along {V K A B : Group₀} (i : GroupHom K A) (p : GroupHom A B)
    (mono : isInjective i) (zero : (x : fst K) → isInKer p (fst i x))
    (exact : (x : fst A) → isInKer p x → isInIm i x)
    (j : GroupHom V A) (independent : isInjective j)
    (vanish : (v : fst V) → isInKer p (fst j v)) where
    private
      module E = ExactCyclicLift.Image i p mono zero exact
      line : GroupHom V (kerGroup p)
      fst line x = fst j x , vanish x
      snd line = makeIsGroupHom λ x y → kerGroup≡ p (pres· (snd j) x y)

    axes : GroupHom V K
    axes = compGroupHom line (GroupEquiv→GroupHom (invGroupEquiv E.kernel))

    abstract
      reads : (v : fst V) → fst i (fst axes v) ≡ fst j v
      reads v = cong fst (secEq (fst E.kernel) (fst line v))

      injective : isInjective axes
      injective v h = independent v (sym (reads v) ∙ cong (fst i) h ∙ pres1 (snd i))

open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Fin using (factorEquiv; fzero)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import ChosenCharts using (C; _⊕_; P)
open import SplitKernel using (a₁)
open import MuProduct using (ν³; cube-axis)
open import StableStems.Range using (module Stem)
open import PeriodCharts using (period; both)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import MuClassification using (Candidate)
open import TwentyRimBound using (A; c; thirteen)
open import TwentyTwelveColumn using (P₁₂; E₁₂; module J; module R₁₂; module From)
open import TwentyElevenTransfer using (E₁₁; module On; injective; eleven)
open import ElevenLetterFibre using (James; Agreement)
open import TwentySeventhLong using (exists)
open import TwentyFourteenBinary using (module Size)
import TwentyTwelveBits
import IndexedSuspensions as I
import BinaryBlock

import BinaryFullKernel
import NineClassification
import StableStems.Range

Plane = C 2 ⊕ C 2
Binary = Torsion.group (A 11) (c 11) 8
up = compGroupHom E₁₁ E₁₂
Long = Σ[ x ∈ fst (A 11) ] Period 8 (A 11) x × (¬ Period 4 (A 13) (fst up x))

abstract
  long : T.∥ Long ∥₁
  long = T.map (λ { (v , t , p) → fst (iterate 26 6 4) v , send {n = 8} (iterate 26 6 4) v t ,
    λ h → p (subst (Period 4 (A 46)) (sym (I.Classes.unpack 65 45 _ _ (split 26 6 6 33 v)))
      (send {n = 4} (iterate 32 12 33) _ h)) }) exists

module GivenBasis (e : GroupEquiv P (Stem.G 9 0)) (mark : fst (fst e) a₁ ≡ ν³) where
  module D = From e mark
  private
    module K = BinaryFullKernel.At (c 12) E₁₂ 63 4 Size.twelve-low
      (R₁₂.via 64 thirteen)
    input : fst Plane → fst (StableStems.Range.Stem.G 9 12)
    input k = fst (fst D.basis) (fzero , k)

  abstract
    independent : isInjective D.axis
    independent = K.monic D.axis
      (equivalence-bound (invEquiv (factorEquiv {2} {2})) (fin-bound 4))
      (λ _ x _ z → T.rec T.squash₁ (λ { (y , t) → subst (isInIm D.axis) t (D.cover y) })
        (J.Current.preimage (2 , refl) (1 , refl) x z))

  module Given (h : James) (a : Agreement h) where
    module V = On h a
    module R = PullbackAxes.Along E₁₁ V.H₁₂ injective V.annihilate V.Exact.exact
      D.axis independent (λ k → TwentyTwelveBits.With.zero h (input k))
    abstract
      short : (k : fst Plane) → Period 8 (A 11) (fst R.axes k)
      short k = send {n = 8} R.axes k (both {C 2} {C 2} 8 (period 1 4) (period 1 4) k)

      killed : (k : fst Plane) → isInKer up (fst R.axes k)
      killed k = cong (fst E₁₂) (R.reads k) ∙ J.Current.killed (input k)

    module With (t : Long) where
      private
        module U = BinaryBlock.Split (c 11) up R.axes R.injective killed
          (fst t) (fst (snd t)) (snd (snd t))
      open U.Full 3 4 (0 , refl) (invEquiv (factorEquiv {2} {2})) short eleven public
        using (chart; exponent; first; last)

module Basis (u : Candidate) = GivenBasis (NineClassification.stable u) (cube-axis u)
