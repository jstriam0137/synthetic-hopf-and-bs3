{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenNineDescent where

-- The obstruction to lifting from S¹⁰ is the Whitehead product w₉ν².
-- Its nonvanishing one degree lower gives surjectivity here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fifth-stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (module Torsion)
import StemSeven.EtaPre as Pre
import SquareOrder
import JamesSuspension

B₉ = π'Gr 23 (S₊∙ 9)
B₁₀ = π'Gr 24 (S₊∙ 10)
B₁₁ = π'Gr 25 (S₊∙ 11)
module Nine = JamesSuspension.Next 7 21
module Ten = JamesSuspension.Next 8 22
E₉ = Nine.E
E₁₀ = Ten.E
q = compGroupHom E₉ E₁₀
module U = Chart 1 (Stem.G 6 9) (sixth-stem 9)
module V = Chart 1 (Stem.G 6 11) (sixth-stem 11)
module W = Chart 239 (Stem.G 7 8) (seventh-stem 8)
Live = ¬ (fst Nine.attaching U.generator ≡ 1π' 23)
P₉ = Nine.Current.attaching
P₁₀ = Ten.Current.attaching
wσ = fst P₉ W.generator
wν² = fst P₁₀ V.generator

abstract
  nine : Live → isSurjective E₉
  nine live = Nine.InRange.from-kernel (2 , refl) (1 , refl) U.bound _
    (Nine.Previous.killed U.generator) live

  ten : isSurjective E₁₀
  ten = Ten.InRange.onto (4 , refl) (3 , refl) λ x _ → isContr→isProp (fifth-stem 12) x _

  onto : Live → isSurjective q
  onto live = compSurjective E₉ E₁₀ (nine live) ten

  order : Period 2 B₉ wσ
  order = subst (Period 2 B₉) (cong (fst P₉) (sym (seventh-stem-at-one 8)))
    (send {n = 2} (Pre.With.At.by (σ 7) (S₊∙ 9)) Nine.J.W.square
      (SquareOrder.OddSquare.On.twice 6 32 refl))

  small : (v : fst (Stem.G 7 8)) → Period 2 B₉ (fst P₉ v)
  small v = let n = fst (invEq (fst (seventh-stem 8)) v)
    in subst (Period 2 B₉) (sym (homPresℤ· P₉ W.generator (pos n)) ∙ cong (fst P₉) (W.generates v))
      (send {n = 2} (Torsion.scale B₉ (π'-comm 22 {A = S₊∙ 9}) n) wσ order)

  ker₉ : (x : fst B₉) → isInKer E₉ x → Period 2 B₉ x
  ker₉ x p = T.rec (S.squash₂ _ _) (λ { (v , t) → subst (Period 2 B₉) t (small v) })
    (Nine.Current.preimage (1 , refl) (0 , refl) x p)

  ker₁₀ : (x : fst B₁₀) → isInKer E₁₀ x → Period 2 B₁₀ x
  ker₁₀ x p = T.rec (S.squash₂ _ _) (λ { (v , t) →
    subst (Period 2 B₁₀) t (send {n = 2} P₁₀ v (V.period v)) })
    (Ten.Current.preimage (3 , refl) (2 , refl) x p)
