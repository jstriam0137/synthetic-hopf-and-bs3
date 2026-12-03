{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrdinaryCutoffBarPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Milnor
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Extension
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Read
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Restrict
import HopfInvariantOne.Geometry.FiniteCofiberChartNaturality as Chart
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as Square

module At {X Y : Pointed₀} {S T : EMCoordinates} (p : Observations X S) (q : Observations Y T)
  (a : Stage.next p →∙ Stage.next q) (b : X →∙ Y) (sq : b ∘∙ Stage.projection p ≡ Stage.projection q ∘∙ a)
  (range : Milnor.Cutoffs) (s k w : ℕ) (ample : w ≤ 2 + k) where
  private
    c = Cof.Construction.map (Stage.projection p) (Stage.projection q) a b sq
    module A (n : ℕ) = Chart.Cell p n using (module F; module In)
    module B (n : ℕ) = Chart.Cell q n using (module F; module In)
    module V = Extension.At range s (2 + k) w ample (B.F.Q k) using (Values; module In)
    module P = Restrict.At range s (2 + k) w ample c using (module From)
    module F = Square.At (Stage.projection p) (Stage.projection q) a b sq using (module S)
  module From (v : V.Values) (r : ℕ) (i : r ≤ w) where
    private
      n = k + r
      module L = Read.At.From range s (2 + k) w ample (A.F.Q n) (P.From.values v) r i using (pull; on-word)
      module R = Read.At.From range s (2 + k) w ample (B.F.Q n) v r i using (pull; on-word)
      module E = V.In v r i using (extension)
      module W = Bar.In range r using (B)
      module Z = Forms.At (W.B s) (W.B (suc s)) ℤ/2 using (form-equal)
      module C = Chart.At.Ordinary p q a b sq n using (module Covered)
    module Covered (low : A.F.Coverage n) (high : B.F.Coverage n) where
      abstract
        natural : (x : A.F.π n .fst) → L.pull .fst (A.In.read n low x)
          ≡ R.pull .fst (B.In.read n high (πAbMap n F.S.T.on-fiber .fst x))
        natural x = Z.form-equal (GroupHom≡ (funExt λ z →
          L.on-word (A.In.read n low x) z
          ∙ cong (A.In.read n low x .fst .fst) (P.From.In.commutes v r i z)
          ∙ C.Covered.pairing low high x (E.extension .fst z)
          ∙ sym (R.on-word (B.In.read n high (πAbMap n F.S.T.on-fiber .fst x)) z)))
