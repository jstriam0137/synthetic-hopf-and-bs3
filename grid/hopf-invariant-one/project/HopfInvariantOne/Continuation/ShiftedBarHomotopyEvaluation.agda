{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ShiftedBarHomotopyEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.ReducedModTwoExponent using (doubles)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Pull
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as Homotopy

module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s)
  (range : Grading.Cutoffs) (w origin s k : ℕ) (a : w ≤ k) where
  private
    module M = Homotopy.At X i range w origin
    C = PointedArrow.Cofiber (i (suc s))
    module V = Word.At range (suc (s + origin)) (suc k) w (M.up a) C
    module Q = Word.At range (s + origin) (suc k) w (M.up a) C
    module H = Word.At range (suc (s + origin)) k w a (PointedArrow.Cofiber (i (2 + s)))
    module F = AbGroupStr (ℤ/2 .snd)

  module Compare (l v : M.Row (suc s) k a) (ll : M.Lower (suc s) k a l) (vv : M.Lower (suc s) k a v)
    (cond : M.Conditions (suc s) k a l v ll vv)
    (r : ℕ) (b : r ≤ w) (f : Full.Forms.G C (2 + (k + r)) .fst) where
    private
      module D = Geo.Differential (i (2 + s)) (i (suc s)) ℤ/2 (suc (k + r))
      module B = Bar.In range r
      module G = AbGroupStr (V.H r .snd)
      module Z = Forms.At (B.B (s + origin)) (B.B (suc (s + origin))) ℤ/2
      read = f .fst .fst
      plus = IsGroupHom.pres· (f .fst .snd)
    Incoming = (h : H.H r .fst) → read (D.differential .fst h) ≡ F.0g
    agrees : Incoming → (x : B.B (suc (s + origin)) .fst) → B.boundary (s + origin) .fst x ≡ AbGroupStr.0g (B.B (s + origin) .snd) →
      read (l r b .fst x) ≡ read (v r b .fst x)
    agrees incoming x cycle = PT.rec (F.is-set _ _) compute (M.homotopy (suc s) k a l v ll vv cond)
      where
      z = B.unit-leading (suc (s + origin)) .fst x
      L = l r b .fst x
      R = v r b .fst x
      compute : Σ[ h ∈ H.Values ] M.Equations (suc s) k a l v ll vv h → read L ≡ read R
      compute (h , prev , eq , _) = sym (cong read (G.+IdR L))
        ∙ cong (λ n → read (L G.+ n)) (sym (doubles _ C R)) ∙ cong read (G.+Assoc L R R)
        ∙ plus (L G.+ R) R ∙ cong (λ n → n F.+ read R) vanishes ∙ F.+IdL (read R)
        where
        module P = Pull.At.From range (s + origin) (suc k) w (M.up a) C prev r b
        a₀ = D.differential .fst (H.In.extension h r b .fst z)
        dz = B.differential (s + origin) .fst z
        a₁ = Q.In.extension prev r b .fst dz
        positive-zero : read a₁ ≡ F.0g
        positive-zero = sym (P.on-word f dz) ∙ cong (P.pull .fst f .fst .fst) (B.on-unit (s + origin) x ∙ cong (_, x) cycle)
          ∙ Z.vanishes (P.pull .fst f) x
        vanishes : read (L G.+ R) ≡ F.0g
        vanishes = cong read (sym (cong₂ G._+_ (V.In.on-unit l r b x) (V.In.on-unit v r b x)) ∙ sym (eq r b z))
          ∙ plus a₀ a₁ ∙ cong₂ F._+_ (incoming _) positive-zero ∙ F.+IdL _
