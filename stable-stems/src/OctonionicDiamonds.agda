{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicDiamonds where

-- Expand both four-edge loops. Each innermost edge along the second
-- join meridian is now the image of the specified mixed square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (north; south)
open import BS3OctonionicProjection using (projection)
import CofiberLoopPower
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.Join as Jn
open import BS3OctonionicLaw using (MultiplicationLaw)
open import OctonionicRotation using (Q; u; Space; origin; cycle; multiply; module Mixed)
import OctonionicRotation as Rotation
import SyntheticGeometry.BS3.JoinDiamond as Shape

private
  module Trace {A : Type₀} (f : Space → A) where
    Segment = (a b : Q) → f (Jn.inl a) ≡ f (Jn.inr b)

    trace : Segment → Q → Q → f origin ≡ f origin
    trace v a b = ((v u u ∙ sym (v a u)) ∙ v a b) ∙ sym (v u b)

    abstract
      expand : (a b : Q) →
        cong f (cycle a b) ≡ trace (λ x y → cong f (Jn.push x y)) a b
      expand a b =
        let p = Jn.push u u
            q = sym (Jn.push a u)
            r = Jn.push a b
            s = sym (Jn.push u b)
        in cong-∙ f ((p ∙ q) ∙ r) s
          ∙ cong (_∙ cong f s) (cong-∙ f (p ∙ q) r ∙ cong (_∙ cong f r) (cong-∙ f p q))

module On (k : ℕ) where
  module R = Rotation.On k
  open R using (read; rotate)

  private
    module P = CofiberLoopPower.On 14 (S₊∙ 8) projection
    src = fst (P.power k) north
    dst = fst (P.power k) south
    at-origin : Space → Path (typ P.K) src dst
    at-origin y = read (multiply origin y)
    norm : Space → Space → Path (typ P.K) dst dst
    norm y z = sym (at-origin y) ∙ read (multiply z y)
    module Inside (y : Space) = Trace {A = Path (typ P.K) dst dst} (norm y)

  -- The only occurrence in the inner trace where both join coordinates
  -- vary. The other three sides use the same formula at a unit input.
  edge : (y : Space) → Inside.Segment y
  edge y a b i = norm y (Jn.push a b i)

  diamond : (a b c d : Q) → (j : I) (i : I) →
    edge (Jn.push c d j) a b i ≡
      sym (at-origin (Jn.push c d j)) ∙ read (Mixed.square a b c d i j)
  diamond a b c d j i = refl

  -- The change of coordinates applies uniformly over the entire square.
  -- It preserves its four boundary paths, so replacing a square in
  -- the four-edge trace requires no new gluing assumptions.
  module Normal (a b c d : Q) where
    module N = Rotation.Normal.At a b c d
    square = Shape.Shape.square Q Q _ _ _ _ N.result

    abstract
      commutator-edge : (i j : I) → edge (Jn.push c d j) a b i ≡
        sym (at-origin (Jn.push c d j)) ∙ read (square i j)
      commutator-edge i j = cong (λ z → sym (at-origin (Jn.push c d j)) ∙ read z)
        (λ k → N.square-agrees (~ k) i j)

  turn : Q → Q → Space → R.R.Omega
  turn a b y = subst (λ p → p ≡ p) (lCancel (at-origin y))
    (Inside.trace y (edge y) a b)

  private module Outside (a b : Q) = Trace (turn a b)

  -- A signed composite of four turns. Each turn evaluates four edges.
  rotation : (a b c d : Q) → turn a b origin ≡ turn a b origin
  rotation a b = Outside.trace a b (λ c d → cong (turn a b) (Jn.push c d))

  Test = (a b c d : Q) → rotation a b c d ≡ refl

  private
    abstract
      agrees : (a b : Q) → rotate a b ≡ turn a b
      agrees a b = funExt λ y → cong (subst (λ p → p ≡ p) (lCancel (at-origin y)))
        (Inside.expand y a b)

  abstract
    reduce : MultiplicationLaw k → Test
    reduce h a b c d = sym (Outside.expand a b c d)
      ∙ subst (λ f → cong f (cycle c d) ≡ refl) (agrees a b) (R.reduce h a b c d)

    restore : Test → MultiplicationLaw k
    restore t = R.restore λ a b c d →
      subst (λ f → cong f (cycle c d) ≡ refl) (sym (agrees a b))
        (Outside.expand a b c d ∙ t a b c d)
