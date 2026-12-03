{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarAllCoefficientLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Transport
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarWordExtensionLinearity as Linear
import HopfInvariantOne.Geometry.StableOperationWordAction as Act
import HopfInvariantOne.Geometry.FreeBarCoefficientAction as Coef
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Basis

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module E = Ext.At range s k w ample X using (H; Values; module In)
  module In (values : E.Values) (a t : ℕ) (ok : suc a + t ≤ w) where
    private
      e = suc a
      r = e + t
      H : ℕ → AbGroup ℓ-zero
      H j = coHomRedGr (suc j) ℤ/2 X
      fits : t ≤ w
      fits = ≤-trans ≤SumRight ok
      stable : e < suc (k + t)
      stable = suc-≤-suc (≤-trans ≤SumLeft (≤-trans ok (≤-trans ample ≤SumLeft)))
      shift : (k + t) + e ≡ k + r
      shift = sym (+-assoc k t e) ∙ cong (k +_) (+-comm t e)
      module L = E.In values t fits using (extension)
      module R = E.In values r ok using (extension)
      module C = Coef.At range a t s using (acts-on; on-basis)
      module B = Basis.At.Sum e using (basis; hom-agreement)
      module F = Bar.In range t using (free-leading)
    module On (z : F.free-leading s .fst) where
      private
        module O = Act.At.On (k + t) e stable X (L.extension .fst z) using (evaluation)
        lhs rhs : AbGroupHom (Basis.At.Free e) (E.H r)
        lhs = compGroupHom (C.acts-on z) R.extension
        rhs = compGroupHom O.evaluation (Transport.At.hom H shift)
        axis : ∀ θ bit → lhs .fst (B.basis θ .fst bit) ≡ rhs .fst (B.basis θ .fst bit)
        axis θ false = IsGroupHom.pres1 (compGroupHom (B.basis θ) lhs .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (B.basis θ) rhs .snd))
        axis θ true = cong (R.extension .fst) (C.on-basis θ z) ∙ Linear.At.By.linear range s k w ample X values a θ t ok z
      linear : (c : Basis.At.Free e .fst) → R.extension .fst (C.acts-on z .fst c) ≡ rhs .fst c
      linear = B.hom-agreement (E.H r) lhs rhs axis
