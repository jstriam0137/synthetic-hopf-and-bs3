{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BarRowsPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Pull
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H

module At (X Y : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s) (j : (s : ℕ) → Y (suc s) →∙ Y s)
  (range : Grading.Cutoffs) (w : ℕ) where

  private
    module S = H.At X i range w
    module T = H.At Y j range w
    C = PointedArrow.Cofiber
    module F (s d : ℕ) = Geo.Differential (i (suc s)) (i s) ℤ/2 d
    module G (s d : ℕ) = Geo.Differential (j (suc s)) (j s) ℤ/2 d
    module P (r : ℕ) = Bar.In range r
  Map : ℕ → Type₀
  Map s = C (i s) →∙ C (j s)
  Chain : (s : ℕ) → Map s → Map (suc s) → Type₀
  Chain s f g = (d : ℕ) (u : coHomRed d ℤ/2 (C (j (suc s)))) →
    coHomFun∙ (suc d) f (G.differential s d .fst u) ≡ F.differential s d .fst (coHomFun∙ d g u)
  Past : (s : ℕ) → Map s → Type₀
  Past zero g = Cubical.Data.Unit.Unit
  Past (suc s) g = Σ[ f ∈ Map s ] (Chain s f g × Past s f)

  module AtRow (s k : ℕ) (a : w ≤ k) (f : Map s) (v : T.Row s k a) where
    open Pull.At.From range s (suc k) w (T.up a) f v public using (values; module In)

  rows : (s k : ℕ) (a : w ≤ k) (f : Map s) → Past s f → (v : T.Row s k a) → T.Lower s k a v →
    S.Lower s k a (AtRow.values s k a f v)
  rows zero k a f past v low = tt
  rows (suc s) k a f (g , square , past) v (u , law , low) =
    L.values , commute , rows s (suc k) (T.up a) g past u low
    where
    module L = AtRow s (suc k) (T.up a) g u
    module U = AtRow (suc s) k a f v
    commute : S.Law s k a L.values U.values
    commute r b z = cong (F.differential s d .fst) (U.In.commutes r b z) ∙ sym (square d _)
      ∙ cong (coHomFun∙ (suc d) g) (law r b z) ∙ sym (L.In.commutes r b (P.differential r s .fst z))
      where d = 2 + (k + r)
