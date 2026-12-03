{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SlantedWangBarRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SphereBarRowsAlongMap as Pull
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as Shifted
import HopfInvariantOne.Continuation.StaircaseSlantedBarRow as Slant

module At (b c w h R : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + R ≡ b)
  (room : w ≤ 3 + h) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    p = b + (7 + suc c)
    u = suc p
    m = 6 + (c + R)
    q = suc m
    module F = Canonical.Factor.On (suc b) w fits s
    module G = Canonical.Factor.On (suc c) w fits′ t
    module W = Window.At (suc b) (suc c) w fits fits′
    module V = Vertical.At (suc b) (suc c) u w fits fits′ W.room s t
    module M = H.At V.C V.d range w
    module S = Shifted.At F.X F.step range w 1
    grade : (i : ℕ) → i + (2 + u) ≡ (i + (4 + h)) + q
    grade i = subst (λ b′ → i + (2 + suc (b′ + (7 + suc c))) ≡ (i + (4 + h)) + q) restores (solveℕ!)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module T = Rows.At p w W.room range tower
      module N = W.Into s t tower
      module P = Pull.At V.C V.d p w W.room range tower
      a = M.up T.a4
      b₃ = S.up room
    module From (e : N.OrientedExtension) (choice : T.Comparison) (y : S₊∙ q →∙ PointedArrow.Cofiber (G.step 1)) where
      private
        module U = P.Along (e .fst) choice
        module AtSlot (j : ℕ) = Slant.At.Along F.X G.X F.step G.step j m y
      module Third = AtSlot.From 3 range 4 (2 + u) (4 + h) w a b₃ (grade 0) U.row
      module Second = AtSlot.From 2 range 3 (3 + u) (5 + h) w (M.up a) (S.up b₃) (grade 1) (U.prefix .fst)
      module First = AtSlot.From 1 range 2 (4 + u) (6 + h) w (M.up (M.up a)) (S.up (S.up b₃)) (grade 2)
        (U.prefix .snd .snd .fst)
      module Head = AtSlot.From 0 range 1 (5 + u) (7 + h) w (M.up (M.up (M.up a))) (S.up (S.up (S.up b₃))) (grade 3)
        (U.prefix .snd .snd .snd .snd .fst)
      v₃ : S.Row 3 (3 + h) room
      v₃ = Third.values
      v₂ : S.Row 2 (4 + h) (S.up room)
      v₂ = Second.values
      v₁ : S.Row 1 (5 + h) (S.up (S.up room))
      v₁ = First.values
      v₀ : S.Row 0 (6 + h) (S.up (S.up (S.up room)))
      v₀ = Head.values
