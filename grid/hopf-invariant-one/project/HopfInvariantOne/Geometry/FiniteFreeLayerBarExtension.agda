{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bool
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as B
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as P
import HopfInvariantOne.Geometry.FiniteFreeLayerGeneratorExtension as Ext
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Degree

module Bar (range : G.Cutoffs) (s : ℕ) where
  Y : ℕ → AbGroup ℓ-zero
  Y t = B.In.free-leading range t s
  private
    bit : Bool.Line.Two Scalars
    bit false = refl
    bit true = refl
    twice : (t r : ℕ) → Bool.Line.Two (G.In.At.Bar range r t)
    twice t r z = Dual.Points.separates range r t _ _ (λ f → IsGroupHom.pres· (f .snd) z z ∙ bit (f .fst z) ∙ sym (IsGroupHom.pres1 (f .snd)))
  two : (t : ℕ) → Bool.Line.Two (Y t)
  two t (x , y) i = twice t s x i , twice t (suc s) y i
  action : (g e : ℕ) → A.BasisWord e → Y g .fst → Y (g + e) .fst
  action g zero θ z = subst (λ u → Y u .fst) (sym (+-zero g)) z
  action g (suc a) θ z = subst (λ u → Y u .fst) (+-comm (suc a) g) (P.At.action range a θ g s .fst z)

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : G.Cutoffs) (s : ℕ) where
    module L = T.Layer layer using (L; a; degree; offset; within)
    module Y = Bar range s using (Y; action; two)
    Values = (j : Fin (EMCoordinates.count L.L)) → Y.Y (L.offset j) .fst
    module By (values : Values) (t : ℕ) (ok : t ≤ w) where
      module E = Ext.Window.Row base w room layer t ok using (H; Labels; actual; module Graded; module To)
      open E.Graded Y.Y (Y.two t) Y.action values public using (extend; evaluates)
      open E.To (Y.Y t) public using (agree)
    module Generator (j : Fin (EMCoordinates.count L.L)) where
      g = L.offset j
      d = EMCoordinates.degree L.L j
      module E = Ext.Window.Row base w room layer g (L.within j) using (H; Labels; actual)
      private
        p = +-zero d ∙ sym (L.degree j)
      axis : E.Labels
      axis = j , [] , tt , p
      element : E.H .fst
      element = E.actual axis
      computes : (v : Values) → By.extend v g (L.within j) .fst element ≡ v j
      computes v = By.evaluates v g (L.within j) axis
        ∙ sym (substComposite (λ u → Y.Y u .fst) (sym (+-zero g)) q (v j))
        ∙ cong (λ h → subst (λ u → Y.Y u .fst) h (v j)) (isSetℕ g g _ refl) ∙ substRefl (v j)
        where
        q = Degree.Shift.lower L.a g d g (L.degree j) ([] , tt , p) .snd .snd
