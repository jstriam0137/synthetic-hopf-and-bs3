{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedBarWord where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Param
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Coeff
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar

import HopfInvariantOne.Geometry.IteratedStableOperationDesuspension as D
import HopfInvariantOne.Continuation.ReaderRegradedPull as Gr

module At {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (l : ℕ)
  (a : A →∙ (Ω^ l) U) (b : B →∙ (Ω^ l) V) (e : Ω^→ l q ∘∙ a ≡ b ∘∙ p)
  (range : G.Cutoffs) (s k k' w : ℕ) (shift : l + k ≡ k') (room : w ≤ k) (room' : w ≤ k') where
  private
    X = cofib∙ (p .fst)
    Y = cofib∙ (q .fst)
    module P' = Gr.At p q l a b e
    raised : (t : ℕ) → l + (k + t) ≡ k' + t
    raised t = +-assoc l k t ∙ cong (_+ t) shift
  degree : (t : ℕ) → suc (k' + t) ≡ l + suc (k + t)
  degree t = cong suc (sym (raised t)) ∙ sym (+-suc l (k + t))
  on-row : (t : ℕ) → AbGroupHom (coHomRedGr (suc (k' + t)) ℤ/2 Y) (coHomRedGr (suc (k + t)) ℤ/2 X)
  on-row t = P'.pull (suc (k + t)) (degree t)
  private
    module S = Ext.At range s k w room X using (H; Values; module In)
    module T = Ext.At range s k' w room' Y using (H; Values; module In)
  module From (v : T.Values) where
    values : S.Values
    values r b = compGroupHom (v r b) (on-row r)
    module In (r : ℕ) (ok : r ≤ w) where
      private
        module L = S.In values r ok using (extension; on-unit; on-positive-word; module Cell)
        module R = T.In v r ok using (extension; on-unit; on-positive-word; module Cell)
        module P = Bar.In range r using (free-leading)
        module Words = G.In.At range (suc s) r using (module P; lists)
        lhs rhs : AbGroupHom (P.free-leading s) (S.H r)
        lhs = L.extension
        rhs = compGroupHom R.extension (on-row r)
        module C = Test.At.Into range s r (S.H r) lhs rhs using (OnGenerators; OnPositive; complete)
        units : C.OnGenerators
        units z = L.on-unit z ∙ sym (cong (on-row r .fst) (R.on-unit z))
        module Cell (q : Words.P.Profile) where
          private
            module H = Param.Cell s k w room r ok q using (t; e; fits; stable; shifts)
            module Tail = G.In.At range s H.t using (module Sum; lists)
            grade = R.Cell.tail-profile q
            module J = Param.Cell s k' w room' r ok q using (fits; stable; shifts)
            output : suc ((k' + H.t) + H.e) ≡ l + (suc (k + H.t) + H.e)
            output = cong (λ j → suc (j + H.e)) (sym (raised H.t)) ∙ sym (D.out-degree l (k + H.t) H.e)
          word : (z : Basis.Labels (Words.lists q)) → L.Cell.generator q z ≡ on-row r .fst (R.Cell.generator q z)
          word (i , z) = cong (subst (λ j → coHomRed (suc j) ℤ/2 X) H.shifts)
            (sym (P'.Action.linear (k + H.t) H.e H.stable θ (raised H.t) J.stable (degree H.t) output val))
            ∙ P'.cast (cong suc H.shifts) (cong suc J.shifts) output (degree r)
                (Act.At.On.action (k' + H.t) H.e J.stable θ Y .fst val)
            where
            θ = Coeff.At.Sum.basis H.e i .fst true
            val = v H.t H.fits .fst (Tail.Sum.basis grade .fst (Basis.axis (Tail.lists grade) z))
        positive : C.OnPositive
        positive q z = L.on-positive-word q z ∙ Cell.word q z ∙ sym (cong (on-row r .fst) (R.on-positive-word q z))
      abstract
        commutes : (x : P.free-leading s .fst) → lhs .fst x ≡ rhs .fst x
        commutes = C.complete units positive
