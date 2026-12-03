{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardBarHomotopyTranspose where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; GroupHom≡)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Num
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Pull
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Dual
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo

module At {X : Pointed₀} {A B : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (range : G.Cutoffs)
  (s k w : ℕ) (large : w ≤ 3 + k) (small : w ≤ 2 + k) (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module R = Bar.In range t using (B; free-leading; differential)
    module M = Full.Layer f (suc n) using (Q; Coverage; module F)
    module O = Full.Layer g n using (Q; Coverage; module F)
    module Gₘ = AbGroupStr (coHomRedGr (4 + n) ℤ/2 M.Q .snd)
    module H₀ = Ext.At range s (3 + k) w large M.Q using (Values; module In)
    module H₁ = Ext.At range (suc s) (2 + k) w small O.Q using (Values; module In)
    module U = Ext.At range (suc s) (3 + k) w large M.Q using (Values; module In)
    module Low = Forms.At (R.B s) (R.B (suc s)) Scalars using (Forms)
    module Mid = Forms.At (R.B (suc s)) (R.B (2 + s)) Scalars using (Forms; form-equal)
    module Add = AbGroupStr (Mid.Forms .snd)
    module D = Geo.Differential (Stage.projection g) (Stage.projection f) ℤ/2 (3 + n) using (differential)
    module δ = Cobar.In.Step range t s using (differential)
  module From (c : M.Coverage) (d : O.Coverage) (prior : H₀.Values) (next : H₁.Values) (left right : U.Values) where
    private
      module P = Dual.Pair.In f g n c d using (differential; on-class)
      numeric : (i : ℕ) → AbGroupHom (Forms.At.Forms (R.B i) (R.B (suc i)) ℤ/2) (Forms.At.Forms (R.B i) (R.B (suc i)) Scalars)
      numeric i = GroupEquiv→GroupHom (Num.At.numeric (R.B i) (R.B (suc i)))
      module Source = Pull.At.From range s (3 + k) w large M.Q prior t ok using (pull)
      module Target = Pull.At.From range (suc s) (2 + k) w small O.Q next t ok using (pull)
      module Side (m : U.Values) = Pull.At.From range (suc s) (3 + k) w large M.Q m t ok using (pull)
    back : AbGroupHom M.F.G Low.Forms
    back = compGroupHom Source.pull (numeric s)
    ahead : AbGroupHom O.F.G Mid.Forms
    ahead = compGroupHom Target.pull (numeric (suc s))
    side : U.Values → AbGroupHom M.F.G Mid.Forms
    side m = compGroupHom (Side.pull m) (numeric (suc s))
    Law = (z : R.free-leading (suc s) .fst) →
      D.differential .fst (H₁.In.extension next t ok .fst z) Gₘ.+ H₀.In.extension prior t ok .fst (R.differential s .fst z)
      ≡ U.In.extension left t ok .fst z Gₘ.+ U.In.extension right t ok .fst z
    abstract
      transpose : Law → (α : M.F.G .fst) →
        δ.differential .fst (back .fst α) Add.+ ahead .fst (P.differential .fst α)
        ≡ side left .fst α Add.+ side right .fst α
      transpose law α = Mid.form-equal {x = l} {y = r'} (GroupHom≡ (funExt point))
        where
        β : AbGroupHom (coHomRedGr (4 + n) ℤ/2 M.Q) Scalars
        β = compGroupHom (α .fst) (GroupEquiv→GroupHom binary)
        l r' : Mid.Forms .fst
        l = δ.differential .fst (back .fst α) Add.+ ahead .fst (P.differential .fst α)
        r' = side left .fst α Add.+ side right .fst α
        module S = AbGroupStr (Scalars .snd)
        point : (z : R.free-leading (suc s) .fst) →
          (δ.differential .fst (back .fst α) Add.+ ahead .fst (P.differential .fst α)) .fst .fst z
          ≡ (side left .fst α Add.+ side right .fst α) .fst .fst z
        point z = cong (S._+_ (β .fst p)) (cong (binary .fst .fst) (P.on-class α h))
          ∙ sym (IsGroupHom.pres· (β .snd) p dh) ∙ cong (β .fst) (Gₘ.+Comm p dh ∙ law z)
          ∙ IsGroupHom.pres· (β .snd) (U.In.extension left t ok .fst z) (U.In.extension right t ok .fst z)
          where
          p : coHomRedGr (4 + n) ℤ/2 M.Q .fst
          p = H₀.In.extension prior t ok .fst (R.differential s .fst z)
          h : coHomRedGr (3 + n) ℤ/2 O.Q .fst
          h = H₁.In.extension next t ok .fst z
          dh : coHomRedGr (4 + n) ℤ/2 M.Q .fst
          dh = D.differential .fst h
