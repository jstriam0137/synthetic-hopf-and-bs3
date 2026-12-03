{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteZeroGradeAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; isProp≤; ≤-trans; ≤SumLeft; ≤SumRight; ¬-<-zero)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Geometry.FiniteFreeLayerGeneratorExtension as Ext
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Shift
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {X : Pointed₀} {h : ℕ} (layer : T.Layer h X) where
    private module L = T.Layer layer using (L; a; offset; degree; within)
    open EMCoordinates L.L using (count; degree)
    module R (t : ℕ) (b : t ≤ w) = Ext.Window.Row base w room layer t b using (H; Labels; actual; module To)
    module Gen (j : Fin count) where
      g = L.offset j
      b = L.within j
      p = +-zero (degree j) ∙ sym (L.degree j)
      axis : R.Labels g b
      axis = j , [] , tt , p
      element = R.actual g b axis
    module Into (Y : ℕ → AbGroup ℓ-zero) (positive : (r : ℕ) → isProp (Y (suc r) .fst)) where
      Map = (r : ℕ) (b : r ≤ w) → AbGroupHom (R.H r b) (Y r)
      module Pair (f g : Map) (on : (j : Fin count) → f (Gen.g j) (Gen.b j) .fst (Gen.element j) ≡ g (Gen.g j) (Gen.b j) .fst (Gen.element j)) where
        private
          module Axis (j : Fin count) where
            k = Gen.g j
            E : ℕ → Type₀
            E t = degree j + 0 ≡ L.a + t
            P : (t : ℕ) → t ≤ w → E t → Type₀
            P t b q = let x = R.actual t b (j , [] , tt , q) in f t b .fst x ≡ g t b .fst x
            empty-axis : (t : ℕ) (b : t ≤ w) (q : E t) → P t b q
            empty-axis t b q = J (λ t p → (b : t ≤ w) (q : E t) → P t b q)
              (λ b q → subst2 (P k) (isProp≤ (Gen.b j) b) (isSetℕ _ _ (Gen.p j) q) (on j)) k≡t b q
              where
              k≡t : k ≡ t
              k≡t = sym (+-zero k) ∙ Shift.Shift.lower L.a k (degree j) t (L.degree j) ([] , tt , q) .snd .snd
          first : (b : 0 ≤ w) (i : R.Labels 0 b) → f 0 b .fst (R.actual 0 b i) ≡ g 0 b .fst (R.actual 0 b i)
          first b (j , [] , a , p) = Axis.empty-axis j 0 b p
          first b (j , a ∷ v , ok , p) = Empty.rec (¬-<-zero (subst (0 <_) zero-degree pos-degree))
            where
            zero-degree = Shift.Shift.lower L.a (L.offset j) (degree j) 0 (L.degree j) (a ∷ v , ok , p) .snd .snd
            pos-degree : 0 < L.offset j + (a + W.degree v)
            pos-degree = ≤-trans (≤-trans (ok .fst) ≤SumLeft) ≤SumRight
        agrees : (r : ℕ) (b : r ≤ w) (x : R.H r b .fst) → f r b .fst x ≡ g r b .fst x
        agrees zero b = R.To.agree 0 b (Y 0) (f 0 b) (g 0 b) (first b)
        agrees (suc r) b x = positive r _ _
