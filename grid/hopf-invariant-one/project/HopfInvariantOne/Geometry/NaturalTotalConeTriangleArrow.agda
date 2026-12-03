{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalTotalConeTriangleArrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (symIso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (Σ-syntax)
import HopfInvariantOne.Geometry.NaturalTotalConeTriangle as Triangle

unit-left : ∀ {ℓ} {Z : Type ℓ} {x y : Z} (p : x ≡ y) → refl ∙ p ≡ p
unit-left {x = x} = J (λ y p → refl ∙ p ≡ p) (sym (rUnit (refl {x = x})))

module At {ℓ : Level} (X : Type ℓ) (x : X) where
  module T = Triangle.At X x
  module Edges (d t : T.S) (w : d ≡ t) where
    module C = T.Cells d t w
    Face = Square refl (sym (t .snd)) (cong fst w) (sym (d .snd))
    Match : C.Rotation → Face → Type (ℓ-suc ℓ)
    Match rot θ = {Z : Type ℓ} (n : X → Z) (l : n x ≡ n (d .fst)) (k : C.Side n l) →
      PathP (λ i → Iso.fun (C.Rotation.iso rot n l) k (~ i) ∙ cong n (sym (θ i)) ≡ k i)
        (sym (rUnit l)) (unit-left (cong n (t .snd)))
    Result = Σ[ θ ∈ Face ] Match (T.rotation d t w) θ
  private
    b : T.S
    b = x , refl
    base : T.Cells.Rotation b b refl
    T.Cells.Rotation.iso base n l = symIso
    T.Cells.Rotation.natural base h n l k = refl
    initial : (d : T.S) → T.Cells.Rotation d d refl
    initial (y , p) = J (λ y p → T.Cells.Rotation (y , p) (y , p) refl) base p
    computes : T.rotation b b refl ≡ base
    computes = JRefl (λ t w → T.Cells.Rotation b t w) (initial b)
      ∙ JRefl (λ y p → T.Cells.Rotation (y , p) (y , p) refl) base
    core : Edges.Match b b refl base (λ i j → x)
    core n l k = (λ i → sym (rUnit (k i))) ▷ sym (JRefl (λ y p → refl ∙ p ≡ p) (sym (rUnit refl)))
    base-result : Edges.Result b b refl
    base-result = (λ i j → x) , subst (λ r → Edges.Match b b refl r (λ i j → x)) (sym computes) core
    at-refl : (d : T.S) → Edges.Result d d refl
    at-refl (y , p) = J (λ y p → Edges.Result (y , p) (y , p) refl) base-result p
  result : (d t : T.S) (w : d ≡ t) → Edges.Result d t w
  result d t w = J (λ t w → Edges.Result d t w) (at-refl d) w
