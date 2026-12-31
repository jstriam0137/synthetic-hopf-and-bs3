{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimThreeHeight where

-- The two axes in degree seventeen have exponents dividing 240.
-- This bounds the ternary height in π₁₈ J₂(S⁴) by three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send)
open import RelativeMultiple using (Killed)
open import PrimaryHeight using (Threshold; module Exact)
import RimWedge as W

F = π'Gr 16 M.Q.fib
J₂ = π'Gr 17 M.stage
A = π'Gr 17 (S₊∙ 4)
K = π'Gr 16 (S₊∙ 10)
Covers = (x : fst F) → T.∥ Σ[ f ∈ GroupHom W.V F ] isInIm f (pos 8 ℤ[ F ]· x) ∥₁

module At (seven : Killed 24 W.H) (ten : Killed 240 K) (four : Killed 2520 A)
  (cover : Covers) where
  private
    scale = Torsion.scale W.V (π'-comm 15 {A = W.W}) 240
    module V = GroupStr (snd W.V)
    abstract
      wedge : Killed 240 W.V
      wedge x = multiply W.V x 120 2 ∙ cong (pos 120 ℤ[ W.V ]·_) (W.split x)
        ∙ sym (multiply W.V (W.v x) 120 2)
        ∙ IsGroupHom.pres· (snd scale) (fst W.i (fst W.forget x)) (fst W.j (fst W.other x))
        ∙ cong₂ V._·_ (send {n = 240} W.i _ (multiply W.H _ 10 24
          ∙ cong (pos 10 ℤ[ W.H ]·_) (seven _) ∙ rUnitℤ· W.H (pos 10)))
          (send {n = 240} W.j _ (ten _)) ∙ V.·IdL _

      fibre : Killed 1920 F
      fibre x = T.rec (S.squash₂ _ _) (λ { (f , a) → T.rec (S.squash₂ _ _)
        (λ { (y , p) → multiply F x 240 8 ∙ cong (pos 240 ℤ[ F ]·_) (sym p)
          ∙ send {n = 240} f y (wedge y) }) a }) (cover x)

  abstract
    bound : Threshold 3 27 J₂
    bound = Exact.bound (M.Q.A→B 17) (M.Q.B→fib 16) (M.Q.Ker-B→fib⊂Im-A→B 16)
      3 9 3 280 640 (inverse 3 280 1 93 refl) (inverse 3 640 1 213 refl) four fibre
