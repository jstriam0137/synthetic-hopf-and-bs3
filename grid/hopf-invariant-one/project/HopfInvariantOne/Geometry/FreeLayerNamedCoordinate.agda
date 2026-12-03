{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeLayerNamedCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as E
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.StableOperationWordAction as Act
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Slot

module EmptyWord {X : Pointed₀} (m n : ℕ) (f : X →∙ EM∙ ℤ/2 m) (align : m ≡ n) where
  private
    H : ℕ → Type₀
    H d = coHomRed d ℤ/2 X
    eq : m + 0 ≡ n
    eq = +-zero m ∙ align
    p : m ≡ n
    p = Word.output-degree m [] ∙ eq
  abstract
    computes : coHomFun∙ n f (Slot.Shift.word m n ([] , tt , eq)) ≡ subst H align ST.∣ f ∣₂
    computes = Act.Pull.cast f p (Slot.Shift.u m n)
      ∙ cong (subst H p) (cong ST.∣_∣₂ (∘∙-idʳ f))
      ∙ cong (λ q → subst H q ST.∣ f ∣₂) (isSetℕ m n p align)

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private
      module L = T.Layer layer using (a; k; L; obs; degree; offset; weak; minimum; simple)
      module R = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer; module G)
      H : ℕ → Type₀
      H d = coHomRed d ℤ/2 R.layer
    open EMCoordinates L.L using (count; degree)
    module At (j : Fin count) where
      private
        n m : ℕ
        n = L.a + L.offset j
        m = degree j
        eq : m + 0 ≡ n
        eq = +-zero m ∙ sym (L.degree j)
        p : m ≡ n
        p = Word.output-degree m [] ∙ eq
        f : R.layer →∙ EM∙ ℤ/2 m
        f = R.G.P.projection j
      coordinate : H n
      coordinate = subst H (sym (L.degree j)) ST.∣ f ∣₂
      module In (range : G.Cutoffs) (s : ℕ) where
        private module B = E.Window.Row.Generator base w room layer range s j using (element)
        abstract
          agrees : B.element ≡ coordinate
          agrees = EmptyWord.computes m n f (sym (L.degree j))
