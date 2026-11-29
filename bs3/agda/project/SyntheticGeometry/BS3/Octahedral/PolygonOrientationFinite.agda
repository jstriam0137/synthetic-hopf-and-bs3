{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.PolygonOrientationFinite where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Bool using (Bool; true; false; not; _or_; if_then_else_; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (bool-permutation)

distinct : Axis → Axis → Axis → Bool
distinct i j k = not (eq-fin 3 i j or (eq-fin 3 i k or eq-fin 3 j k))

eq-fin-false : (n : _) (i j : Fin n) → ¬ (i ≡ j) → eq-fin n i j ≡ false
eq-fin-false n i j ne with eq-fin n i j | inspect (eq-fin n i) j
... | false | [ p ]ᵢ = refl
... | true | [ p ]ᵢ = Empty.rec (ne (eq-fin-sound n i j p))

distinct-spec : (i j k : Axis) → ¬ (i ≡ j) → ¬ (i ≡ k) → ¬ (j ≡ k) → distinct i j k ≡ true
distinct-spec i j k a b c = cong₃ (λ x y z → not (x or (y or z)))
  (eq-fin-false 3 i j a) (eq-fin-false 3 i k b) (eq-fin-false 3 j k c)

abstract
  orientation-swapped : (u v w : Vertex)
    → positive-frame u w v ≡ (if distinct (fst u) (fst v) (fst w) then not (positive-frame u v w) else false)
  orientation-swapped u v w = check-equality
    (product-exhaustion vertex-exhaustion (product-exhaustion vertex-exhaustion vertex-exhaustion))
    bool-eqb bool-eqb-sound (λ { (u , v , w) → positive-frame u w v })
    (λ { (u , v , w) → if distinct (fst u) (fst v) (fst w) then not (positive-frame u v w) else false })
    refl (u , v , w)

  orientation-reversed : (u v w : Vertex)
    → positive-frame u v (antipode w) ≡ (if distinct (fst u) (fst v) (fst w) then not (positive-frame u v w) else false)
  orientation-reversed u v w = check-equality
    (product-exhaustion vertex-exhaustion (product-exhaustion vertex-exhaustion vertex-exhaustion))
    bool-eqb bool-eqb-sound (λ { (u , v , w) → positive-frame u v (antipode w) })
    (λ { (u , v , w) → if distinct (fst u) (fst v) (fst w) then not (positive-frame u v w) else false })
    refl (u , v , w)

  orientation-reversed-pole : (u v w : Vertex)
    → positive-frame (antipode u) v w ≡ (if distinct (fst u) (fst v) (fst w) then not (positive-frame u v w) else false)
  orientation-reversed-pole u v w = check-equality
    (product-exhaustion vertex-exhaustion (product-exhaustion vertex-exhaustion vertex-exhaustion))
    bool-eqb bool-eqb-sound (λ { (u , v , w) → positive-frame (antipode u) v w })
    (λ { (u , v , w) → if distinct (fst u) (fst v) (fst w) then not (positive-frame u v w) else false })
    refl (u , v , w)

  bit-equiv : (f : Bool → Bool) → ((b : Bool) → f (not b) ≡ not (f b)) → isEquiv f
  bit-equiv f h = subst isEquiv (funExt agree) (snd (bool-permutation (f true)))
    where
    true-eq : (b : Bool) → bool-eqb true b ≡ b
    true-eq true = refl
    true-eq false = refl
    false-eq : (b : Bool) → bool-eqb false b ≡ not b
    false-eq true = refl
    false-eq false = refl
    agree : (b : Bool) → bool-eqb b (f true) ≡ f b
    agree true = true-eq (f true)
    agree false = false-eq (f true) ∙ sym (h true)
