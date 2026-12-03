{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedBarCoefficientEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; suc-≤-suc; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Bool using (false; true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Raw
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Free
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.StableOperationWordAction as Action
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op

import HopfInvariantOne.Algebra.GradedAbelianTransport as Transport

module At (range : Graded.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module E = Ext.At range s k w ample X using (Values; H; module In)
  module In (values : E.Values) (r : ℕ) (b : r ≤ w) where
    private
      module V = E.In values r b using (extension; on-positive-word; module Cell)
      module P = Free.In range r using (positive-leading)
      module B = Graded.In.At range (suc s) r using (lists; module P; module Sum)
      H : ℕ → AbGroup ℓ-zero
      H = λ l → coHomRedGr (suc l) ℤ/2 X
    module Cell (q : B.P.Profile) where
      private
        module C = V.Cell q using (e; t; tail-profile)
        σ = Graded.In.slot range (q .fst F.zero)
        module Head = Words.Head σ using (coordinate; module R)
        module T = Graded.In.At range s C.t using (module Sum; lists)
        e = C.e
        t = C.t
        fits : t ≤ w
        fits = ≤-trans (subst (t ≤_) (q .snd) ≤SumRight) b
        small : e < suc (k + t)
        small = suc-≤-suc (≤-trans (subst (e ≤_) (q .snd) ≤SumLeft) (≤-trans b (≤-trans ample ≤SumLeft)))
        shifts : (k + t) + e ≡ k + r
        shifts = sym (+-assoc k t e) ∙ cong (k +_) (+-comm t e ∙ q .snd)
        module Coeff = Op.At.Sum e using (Total; basis; hom-agreement)
        into : AbGroupHom Coeff.Total (Bar.Slot.R.H σ)
        into = GroupEquiv→GroupHom Head.R.B.equivalence
      module Tail (z : Words.Labels (T.lists C.tail-profile)) where
        axis = Words.axis (T.lists C.tail-profile) z
        value = values t fits .fst (T.Sum.basis C.tail-profile .fst axis)
        actual : AbGroupHom Coeff.Total (E.H r)
        actual = compGroupHom into (compGroupHom ((_⊗ axis) , makeIsGroupHom (λ l m → ⊗DistL+⊗ {AGr = Bar.Slot.R.H σ} {BGr = Bar.Bar (T.lists C.tail-profile)} l m axis))
          (compGroupHom (B.Sum.basis q) (compGroupHom (P.positive-leading s) V.extension)))
        expected : AbGroupHom Coeff.Total (E.H r)
        expected = compGroupHom (Action.At.On.evaluation (k + t) e small X value) (Transport.At.hom H shifts)
        abstract
          computes : (a : Coeff.Total .fst) → actual .fst a ≡ expected .fst a
          computes = Coeff.hom-agreement (E.H r) actual expected check
            where
            check : ∀ i z → actual .fst (Coeff.basis i .fst z) ≡ expected .fst (Coeff.basis i .fst z)
            check i false = IsGroupHom.pres1 (compGroupHom (Coeff.basis i) actual .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (Coeff.basis i) expected .snd))
            check i true = cong (λ u → V.extension .fst (P.positive-leading s .fst (B.Sum.basis q .fst (u ⊗ axis))))
                (cong (into .fst) (sym (Head.coordinate i)) ∙ secEq (Head.R.B.equivalence .fst) _)
              ∙ V.on-positive-word q (i , z)
