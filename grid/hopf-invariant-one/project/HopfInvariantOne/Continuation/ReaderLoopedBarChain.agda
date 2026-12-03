{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedBarChain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.ReaderRegradedChain as Chain
import HopfInvariantOne.Continuation.ReaderLoopedBarWord as Word

module At {A B C U V W : Pointed₀} (f : A →∙ B) (g : B →∙ C) (p : U →∙ V) (q : V →∙ W) (l : ℕ)
  (a : A →∙ (Ω^ l) U) (b : B →∙ (Ω^ l) V) (c : C →∙ (Ω^ l) W)
  (e : Ω^→ l p ∘∙ a ≡ b ∘∙ f) (z : Ω^→ l q ∘∙ b ≡ c ∘∙ g)
  (range : G.Cutoffs) (s k k' v : ℕ) (shift : l + k ≡ k') (hi : v ≤ k) (hi' : v ≤ k')
  (lo : v ≤ suc k) (lo' : v ≤ suc k') where
  private
    F = cofib∙ (f .fst)
    J' = cofib∙ (g .fst)
    P = cofib∙ (p .fst)
    Q = cofib∙ (q .fst)
    module Top = Word.At f p l a b e range (suc s) k k' v shift hi hi'
    module Prior = Word.At g q l b c z range s (suc k) (suc k') v (+-suc l k ∙ cong suc shift) lo lo'
    module B' (t : ℕ) = Bar.In range t
    dl : (t : ℕ) → coHomRed (suc (k + t)) ℤ/2 F → coHomRed (2 + (k + t)) ℤ/2 J'
    dl t = Geo.Differential.differential f g ℤ/2 (suc (k + t)) .fst
    dh : (t : ℕ) → coHomRed (suc (k' + t)) ℤ/2 P → coHomRed (2 + (k' + t)) ℤ/2 Q
    dh t = Geo.Differential.differential p q ℤ/2 (suc (k' + t)) .fst
  module From (high : Ext.At.Values range (suc s) k' v hi' P) (prior : Ext.At.Values range s (suc k') v lo' Q) where
    private
      module H = Top.From high
      module L = Prior.From prior
      high-row = Ext.At.In.extension range (suc s) k' v hi' P high
      prior-row = Ext.At.In.extension range s (suc k') v lo' Q prior
      high-pull = Ext.At.In.extension range (suc s) k v hi F H.values
      prior-pull = Ext.At.In.extension range s (suc k) v lo J' L.values
    abstract
      square : ((t : ℕ) (i : t ≤ v) (x : B'.free-leading t (suc s) .fst) →
        dh t (high-row t i .fst x) ≡ prior-row t i .fst (B'.differential t s .fst x)) →
        (t : ℕ) (i : t ≤ v) (x : B'.free-leading t (suc s) .fst) →
        dl t (high-pull t i .fst x) ≡ prior-pull t i .fst (B'.differential t s .fst x)
      square law t i x = cong (dl t) (H.In.commutes t i x)
        ∙ sym (Chain.At.chain f g p q l a b c e z (suc (k + t)) (Top.degree t) (Prior.degree t) (high-row t i .fst x))
        ∙ cong (Prior.on-row t .fst) (law t i x) ∙ sym (L.In.commutes t i (B'.differential t s .fst x))
