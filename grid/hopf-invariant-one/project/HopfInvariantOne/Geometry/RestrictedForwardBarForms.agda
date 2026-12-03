{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedForwardBarForms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BarWordExtensionRestriction as Small
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Pull

module At (range : G.Cutoffs) (s k v w : ℕ) (fits : v ≤ w) (small : v ≤ k)
  (large : w ≤ k) (X : Pointed₀) (f : Ext.At.Values range s k w large X) (r : ℕ) (i : r ≤ v) where
  private
    module B = Bar.In range r using (B)
    module R = Small.At range s k v w fits small large X using (restrict; module From)
    module W = Pull.At.From range s k w large X f r (≤-trans i fits) using (pull; on-word)
    module N = Pull.At.From range s k v small X (R.restrict f) r i using (pull; on-word)
    module M = Forms.At (B.B s) (B.B (suc s)) ℤ/2 using (form-equal)
  abstract
    pull : N.pull ≡ W.pull
    pull = GroupHom≡ (funExt (λ α → M.form-equal (GroupHom≡ (funExt (λ x →
      N.on-word α x ∙ cong (α .fst .fst) (R.From.agrees f r i x) ∙ sym (W.on-word α x))))))
