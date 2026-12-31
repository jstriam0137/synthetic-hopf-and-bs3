{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43JoinedSquare where

-- Keep the original transgression paths and change the
-- cancellation. The two secondary values agree on the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (assocₖ; commₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdem using (E; add)
import SqFreeLoops
import EMTrackClass
module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
open import R43IntegralTriangles using (L)
import R43ThirdIntegral as Third

open import R43ThirdAdem
import EMTrackSplitting
import PointwiseRotation as Old
import R43SecondarySquare as S
import EMSecondarySquare
import R43JoinedArms as J₁
open J₁ using (F; V; t; common; at-left; at-right; at-zero; at-bottom)

open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (-ₖ_)
module Split = EMTrackSplitting.Over 59
H : S.P → E 61
H p = add 61 (F (fst p)) (V (snd p))

private
  abstract
    same : S.H ≡ H
    same = funExt λ { (u , v) → cong (add 61 (Sq⁺ 57 4 (Sq⁺ 55 2 (Sq⁺ 54 1 u))))
        (commₖ 61 _ (Sq⁺ 54 7 u) ∙ cong (add 61 (Sq⁺ 54 7 u))
          (sym (R43IntegralTriangles.third58 (Sq⁺ 55 3 v) ∙ sq-3-3-55 v)))
      ∙ assocₖ 61 _ _ _ }

left : (y : S.Y) → H (S.a y) ≡ 0ₖ 61
left (x , y) = Split.join (at-left x) (at-right x y)
right : (z : S.Z) → H (S.b z) ≡ 0ₖ 61
right z = Split.join at-zero (at-bottom z)
module A = EMSecondarySquare.At ℤ/2 59 S.a S.b H (0ₖ 61) left right
module B = A.From (0ₖ 51 , 0ₖ 53) (pt S.I.Z) S.origin
offset : E 60
offset = -ₖ_ {G = ℤ/2} {n = 60} B.start

module On (y : S.Y) (z : S.Z) (h : S.a y ≡ S.b z) where
  value = A.value {y} {z} h
  residual = B.residual {y} {z} h
  module Over (p : y ≡ (0ₖ 51 , 0ₖ 53)) (q : z ≡ pt S.I.Z) where
    private
      module Old₀ = S.B.Over y z p q using (free-loop; loop)
      module New = B.Over y z p q using (free-loop)
    abstract
      formula : S.At.obstruction y z h ≡ residual
      formula = sym (Old₀.free-loop h)
        ∙ cong (λ f → SqFreeLoops.L.val 60 (cong f (Old₀.loop h))) same
        ∙ New.free-loop h

module At (x : E 51) (y : E 53) (z : S.Z)
    (h : S.a (x , y) ≡ S.b z) (e : common (t x) ≡ 0ₖ 61) where
  first second : E 60
  first = Δ.δ 59 (at-left x ∙ e) (cong F (cong fst h) ∙ at-zero)
  second = Δ.δ 59 (at-right x y ∙ e) (cong V (cong snd h) ∙ at-bottom z)
  abstract
    split : On.value (x , y) z h ≡ add 60 first second
    split = Split.split (at-left x) (at-right x y) at-zero (at-bottom z)
      (cong F (cong fst h)) (cong V (cong snd h)) e
