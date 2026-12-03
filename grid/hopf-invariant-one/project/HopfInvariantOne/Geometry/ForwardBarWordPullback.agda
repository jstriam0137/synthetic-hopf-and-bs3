{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardBarWordPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Param
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Coeff
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar

module At (range : G.Cutoffs) (s k w : ℕ) (room : w ≤ k) {X Y : Pointed₀} (f : X →∙ Y) where
  private
    module S = Ext.At range s k w room X using (H; Values; module In)
    module T = Ext.At range s k w room Y using (H; Values; module In)
  module From (v : T.Values) where
    values : S.Values
    values r b = compGroupHom (v r b) (coHomHom∙ (suc (k + r)) f)
    module In (r : ℕ) (ok : r ≤ w) where
      private
        module L = S.In values r ok using (extension; on-unit; on-positive-word; module Cell)
        module R = T.In v r ok using (extension; on-unit; on-positive-word; module Cell)
        module P = Bar.In range r using (free-leading)
        module Words = G.In.At range (suc s) r using (module P; lists)
        lhs rhs : AbGroupHom (P.free-leading s) (S.H r)
        lhs = L.extension
        rhs = compGroupHom R.extension (coHomHom∙ (suc (k + r)) f)
        module C = Test.At.Into range s r (S.H r) lhs rhs using (OnGenerators; OnPositive; complete)
        units : C.OnGenerators
        units z = L.on-unit z ∙ sym (cong (coHomFun∙ (suc (k + r)) f) (R.on-unit z))
        module Cell (q : Words.P.Profile) where
          private
            module H = Param.Cell s k w room r ok q using (t; e; fits; stable; shifts)
            module Tail = G.In.At range s H.t using (module Sum; lists)
            grade = R.Cell.tail-profile q
          word : (l : Basis.Labels (Words.lists q)) → L.Cell.generator q l ≡ coHomFun∙ (suc (k + r)) f (R.Cell.generator q l)
          word (a , z) = cong (subst (λ j → coHomRed (suc j) ℤ/2 X) H.shifts)
            (Act.At.natural (k + H.t) H.e H.stable (Coeff.At.Sum.basis H.e a .fst true) f (v H.t H.fits .fst (Tail.Sum.basis grade .fst (Basis.axis (Tail.lists grade) z))))
            ∙ substCommSlice (λ j → coHomRed (suc j) ℤ/2 Y) (λ j → coHomRed (suc j) ℤ/2 X)
              (λ j → coHomFun∙ (suc j) f) H.shifts _
        positive : C.OnPositive
        positive q z = L.on-positive-word q z ∙ Cell.word q z ∙ sym (cong (coHomFun∙ (suc (k + r)) f) (R.on-positive-word q z))
      abstract
        commutes : (x : P.free-leading s .fst) → lhs .fst x ≡ rhs .fst x
        commutes = C.complete units positive
