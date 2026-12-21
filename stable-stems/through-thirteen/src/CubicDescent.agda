{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicDescent where

-- The fourteenfold suspension embeds π₁₂(S⁵) in the stable seventh
-- stem. Use the resulting ordering to select one desuspended component
-- for a composite of two maps annihilated by three.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import UnstableClient using (double-injective; twelve-five; seventh-stem; eleven-five)
open import BS3OctonionicProjection using (projection; spherical)
open import StemSeven.JamesDescent using (double)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send)
open import SuspensionComposition using (iterate)
open import ThirdEndpoints using (module Axis)
import StemSeven.Parity as P
import LiteralRise
import CubicHighNull
import SuspendedNullSelection
open IsGroupHom

private
  module T = Stem 7
  module U = LiteralRise.From 7 (S₊∙ 5)
  module V = LiteralRise.From 10 (S₊∙ 8)
  module K = GroupStr (snd (π'Gr 10 (S₊∙ 5)))
  E = iterate 11 4 14
  e = T.stabilize 10

  abstract
    injective : isInjective E
    injective x p = double-injective x (P.On.mono projection spherical (fst double x) q)
      where
      y : fst (T.G 0)
      y = fst (iterate 11 4 4) x
      q : y ≡ 1π' 16
      q = sym (retEq (fst e) y) ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) (1π' 16)

module At (f : S₊∙ 8 →∙ S₊∙ 5) (g : S₊∙ 11 →∙ S₊∙ 8)
  (p : Axis.Killed 0 ∣ f ∣₂) (q : Axis.Killed 3 ∣ g ∣₂) where
  private
    module A = SuspendedNullSelection.Along {n = 10} f g

    abstract
      first : Axis.Killed 14 ∣ U.literal 14 f ∣₂
      first = subst (Axis.Killed 14) (sym (U.compare 14 f)) (send {n = 3} (U.rise 14) ∣ f ∣₂ p)

      second : Axis.Killed 17 ∣ V.literal 14 g ∣₂
      second = subst (Axis.Killed 17) (sym (V.compare 14 g)) (send {n = 3} (V.rise 14) ∣ g ∣₂ q)

      lower : ∣ f ∘∙ g ∣₂ ≡ 1π' 11
      lower = sym (K.·IdR u) ∙ cong (u K.·_) (sym twice) ∙ thrice
        where
        u : fst (π'Gr 10 (S₊∙ 5))
        u = ∣ f ∘∙ g ∣₂
        twice : pos 2 ℤ[ π'Gr 10 (S₊∙ 5) ]· u ≡ 1π' 11
        twice = Chart.period 1 (π'Gr 10 (S₊∙ 5)) eleven-five u
        thrice : pos 3 ℤ[ π'Gr 10 (S₊∙ 5) ]· u ≡ 1π' 11
        thrice = send {n = 3} (π'∘∙Hom 10 f) ∣ g ∣₂ q

  high : A.Component 14
  high = CubicHighNull.At.selected (U.literal 14 f) (V.literal 14 g) first second

  private
    module Tower = SuspendedNullSelection.Sphere {n = 10} {d = 4} f g
    module Choice = A.Select 14 (Tower.mono 14 injective) {m = 29} {r = 240}
      (fst twelve-five) (fst (seventh-stem 10)) (Iso.fun ST.PathIdTrunc₀Iso lower) high

  selected : ∥ f ∘∙ g ≡ const∙ _ _ ∥₂
  selected = Choice.selected
