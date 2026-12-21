{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaSigmaMoore where

-- σ² extends over the mod-two Moore space. We retain the literal
-- suspensions realizing both factors so their cone witnesses agree
-- with the two σ-attachments in the secondary square calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.Group.Base using (1π')
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using (doubling)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import DoubleTransport
import BS3OctonionicProjection as Hopf
import StemSeven.SqEight as Sq
open import HigherStems.SigmaSquare using (σ²; representative; class; twice; module R)
open import JoinCompositionClass using (mark-path)
open import Cubical.HITs.Susp using (suspFun; suspFunComp)
import StemSeven.EtaPre as Pre

private
  module W = Sq.On Hopf.projection Hopf.spherical
  module Moore = PointedArrow (doubling 31)

σ₁₈ : S₊∙ 25 →∙ S₊∙ 18
σ₁₈ = W.S.pointed 9
σ₂₅ : S₊∙ 32 →∙ S₊∙ 25
σ₂₅ = W.S.pointed 16

square = σ₁₈ ∘∙ σ₂₅
M = Moore.Cofiber
j = Moore.quotient

b₁ : 8 ≤ 18
b₁ = W.bound 10
b₂ : 8 ≤ 26
b₂ = W.bound 18

abstract
  first : Witness (PointedArrow.Cofiber σ₁₈) 18 8 b₁
  first = W.suspended 10

  second : Witness (PointedArrow.Cofiber (suspMap 31 σ₂₅)) 26 8 b₂
  second = subst (λ u → Witness (PointedArrow.Cofiber u) 26 8 b₂)
    (Pre.With.to-normal σ₂₅) (W.suspended 18)

  mark : class 2 ≡ ST.∣ square ∣₂
  mark = mark-path 30 15 (representative 2) (square)
    (sym (cong fst (Pre.With.to-normal (representative 1)))
     ∙ cong suspFun (sym (cong fst (Pre.With.to-normal σ²)))
     ∙ cong suspFun (suspFunComp (fst (W.S.pointed 7)) (fst (W.S.pointed 14)))
     ∙ suspFunComp (fst (W.S.pointed 8)) (fst (W.S.pointed 15)))

  twice-square : ST.∣ square ∘∙ doubling 31 ∣₂ ≡ 1π' 32
  twice-square = DoubleTransport.twice 31 square
    ∙ cong (pos 2 ℤ[ R.G 2 ]·_) (sym mark) ∙ twice 2

  extends : T.∥ Σ[ m ∈ (M →∙ S₊∙ 18) ] m ∘∙ j ≡ square ∥₁
  extends = T.map (λ p → Moore.specified-extension square p , Moore.specified-extension-codomain square p)
    (Iso.fun (ST.PathIdTrunc₀Iso {a = square ∘∙ doubling 31} {b = const∙ _ _}) twice-square)
