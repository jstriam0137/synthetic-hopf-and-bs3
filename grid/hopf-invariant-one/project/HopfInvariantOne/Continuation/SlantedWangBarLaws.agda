{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SlantedWangBarLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SphereBarRowsAlongMap as Pull
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as Shifted
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.StaircaseSlantedDifferentialDegree as Degree

module At (b c w h R : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + R ≡ b)
  (room : w ≤ 3 + h) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    p = b + (7 + suc c)
    u = suc p
    q = 7 + (c + R)
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module W = Window.At (suc b) (suc c) w fits fits′ using (room; module Into)
    module V = Vertical.At (suc b) (suc c) u w fits fits′ W.room s t using (C; d)
    module M = H.At V.C V.d range w using (up)
    module S = Shifted.At F.X F.step range w 1 using (up; Law; Lower)
    module A (r : ℕ) = Bar.In range r using (differential)
    module D (j d : ℕ) = Geo.Differential (F.step (suc j)) (F.step j) ℤ/2 d using (differential)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module T = Rows.At p w W.room range tower using (Comparison; a4)
      module N = W.Into s t tower using (OrientedExtension)
      module P = Pull.At V.C V.d p w W.room range tower using (module Along)
      module Rw = Slanted.At.Into b c w h R fits fits′ restores room range s t tower using (module From)
    module From (e : N.OrientedExtension) (choice : T.Comparison) (y : S₊∙ q →∙ PointedArrow.Cofiber (G.step 1))
      (chain : Degree.At.Along.Commutes F.X G.X F.step G.step q y) where
      private
        module U = P.Along (e .fst) choice using (row; prefix)
        module Z = Rw.From e choice y using (module Third; module Second; module First; module Head; v₃; v₂; v₁; v₀)
        module C = Degree.At.Along F.X G.X F.step G.step q y using (square)
        a = M.up T.a4
        module AtRow (j k : ℕ) (cap : w ≤ k) = Word.At range j k w cap (PointedArrow.Cofiber (V.d j)) using (module In)
        module B₃ = AtRow.In 4 (2 + u) a U.row using (extension)
        module B₂ = AtRow.In 3 (3 + u) (M.up a) (U.prefix .fst) using (extension)
        module B₁ = AtRow.In 2 (4 + u) (M.up (M.up a)) (U.prefix .snd .snd .fst) using (extension)

      law₂ : S.Law 2 (3 + h) room Z.v₂ Z.v₃
      law₂ r cap z = cong (D.differential 2 (5 + (h + r)) .fst) (Z.Third.In.commutes r cap z)
        ∙ C.square chain 2 (2 + (u + r)) (4 + (h + r)) (Z.Third.fits r) (Z.Second.fits r) (B₃.extension r cap .fst z)
        ∙ cong (Z.Second.coefficient r .fst) (U.prefix .snd .fst r cap z)
        ∙ sym (Z.Second.In.commutes r cap (A.differential r 3 .fst z))

      law₁ : S.Law 1 (4 + h) (S.up room) Z.v₁ Z.v₂
      law₁ r cap z = cong (D.differential 1 (6 + (h + r)) .fst) (Z.Second.In.commutes r cap z)
        ∙ C.square chain 1 (3 + (u + r)) (5 + (h + r)) (Z.Second.fits r) (Z.First.fits r) (B₂.extension r cap .fst z)
        ∙ cong (Z.First.coefficient r .fst) (U.prefix .snd .snd .snd .fst r cap z)
        ∙ sym (Z.First.In.commutes r cap (A.differential r 2 .fst z))

      law₀ : S.Law 0 (5 + h) (S.up (S.up room)) Z.v₀ Z.v₁
      law₀ r cap z = cong (D.differential 0 (7 + (h + r)) .fst) (Z.First.In.commutes r cap z)
        ∙ C.square chain 0 (4 + (u + r)) (6 + (h + r)) (Z.First.fits r) (Z.Head.fits r) (B₁.extension r cap .fst z)
        ∙ cong (Z.Head.coefficient r .fst) (U.prefix .snd .snd .snd .snd .snd .fst r cap z)
        ∙ sym (Z.Head.In.commutes r cap (A.differential r 1 .fst z))

      prefix : S.Lower 3 (3 + h) room Z.v₃
      prefix = Z.v₂ , law₂ , Z.v₁ , law₁ , Z.v₀ , law₀ , tt
