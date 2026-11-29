{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPeriodFinite where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; if_then_else_)
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as W

abstract
  positive-next-test : (u v w : Vertex)
    → (if positive-frame u v w then vertex-eqb (W.square-next u v) w else true) ≡ true
  positive-next-test u v w = Exhaustion.sound
    (product-exhaustion vertex-exhaustion (product-exhaustion vertex-exhaustion vertex-exhaustion))
    (λ { (u , v , w) → if positive-frame u v w then vertex-eqb (W.square-next u v) w else true })
    refl (u , v , w)
  positive-next : (u v w : Vertex) → positive-frame u v w ≡ true → W.square-next u v ≡ w
  positive-next u v w p = vertex-eqb-sound _ _
    (sym (cong (λ b → if b then vertex-eqb (W.square-next u v) w else true) p)
      ∙ positive-next-test u v w)
  negate-frame : (u v w : Vertex)
    → positive-frame u (antipode v) (antipode w) ≡ positive-frame u v w
  negate-frame u v w = check-equality
    (product-exhaustion vertex-exhaustion (product-exhaustion vertex-exhaustion vertex-exhaustion))
    bool-eqb bool-eqb-sound (λ { (u , v , w) → positive-frame u (antipode v) (antipode w) })
    (λ { (u , v , w) → positive-frame u v w }) refl (u , v , w)
