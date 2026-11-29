{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.CornerDiagram where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.Join2 as J2
open import SyntheticGeometry.BS3.Selected.ProjectedDiamond
  using (Corner; AC; BD; BC; AD; Four; component; Diamond; Packed)
open import SyntheticGeometry.BS3.Selected.LongitudeDiagram
  using (four-paths-equal; set-constant)

private
  variable ℓ : Level

module Shape (C : Type ℓ) where
  Labels : Type ℓ
  Labels = Corner × (C × C) → C
  corners : Labels → C → C → C → C → Four C C
  corners l a b c d =
    ((l (AC , a , c) , l (BD , b , d)) , (l (BC , b , c) , l (AD , a , d)))
  Filled : Labels → Type ℓ
  Filled l = (a b c d : C) → Diamond (corners l a b c d)
  Diagram : Type ℓ
  Diagram = Σ Labels Filled
  frame : Diagram → C → C → C → C → Packed C C
  frame u a b c d = corners (u .fst) a b c d , u .snd a b c d

  data-of : Diagram → J2.Data C C C C (J.join C C)
  data-of u .J2.Data.ll a c = J.inl (u .fst (AC , a , c))
  data-of u .J2.Data.lr a d = J.inr (u .fst (AD , a , d))
  data-of u .J2.Data.rl b c = J.inr (u .fst (BC , b , c))
  data-of u .J2.Data.rr b d = J.inl (u .fst (BD , b , d))
  data-of u .J2.Data.left-edge a c d = J.push (u .fst (AC , a , c)) (u .fst (AD , a , d))
  data-of u .J2.Data.right-edge b c d = sym (J.push (u .fst (BD , b , d)) (u .fst (BC , b , c)))
  data-of u .J2.Data.lower-edge c a b = J.push (u .fst (AC , a , c)) (u .fst (BC , b , c))
  data-of u .J2.Data.upper-edge d a b = sym (J.push (u .fst (BD , b , d)) (u .fst (AD , a , d)))
  data-of u .J2.Data.interchange a b c d = u .snd a b c d

  module Descent (point : C) (connected : isConnected 2 C) (groupoid : isGroupoid C)
    (u v : Diagram) (h : (a b c d : C) → frame u a b c d ≡ frame v a b c d) where
    moves : (a b c d : C) → corners (u .fst) a b c d ≡ corners (v .fst) a b c d
    moves a b c d = cong fst (h a b c d)
    at-label : (w : Corner × (C × C)) → u .fst w ≡ v .fst w
    at-label (AC , a , c) = cong (component AC) (moves a point c point)
    at-label (BD , b , d) = cong (component BD) (moves point b point d)
    at-label (BC , b , c) = cong (component BC) (moves point b c point)
    at-label (AD , a , d) = cong (component AD) (moves a point point d)
    labels-path : u .fst ≡ v .fst
    labels-path = funExt at-label

    private
      spectators : {X : Type ℓ} → isSet X → (f : C → C → X) (x y : C)
        → f point point ≡ f x y
      spectators set-X f x y = set-constant point connected set-X (λ x → f x point) x
        ∙ set-constant point connected set-X (f x) y

    fixed : (a b c d : C)
      → cong (λ l → corners l a b c d) labels-path ≡ moves a b c d
    fixed a b c d = four-paths-equal _ _ each
      where
      each : (k : Corner)
        → cong (component k) (cong (λ l → corners l a b c d) labels-path)
          ≡ cong (component k) (moves a b c d)
      each AC = spectators (groupoid _ _)
        (λ x y → cong (component AC) (moves a x c y)) b d
      each BD = spectators (groupoid _ _)
        (λ x y → cong (component BD) (moves x b y d)) a c
      each BC = spectators (groupoid _ _)
        (λ x y → cong (component BC) (moves x b c y)) a d
      each AD = spectators (groupoid _ _)
        (λ x y → cong (component AD) (moves a x y d)) b c

    whole-square : (a b c d : C)
      → PathP (λ i → Diamond (corners (labels-path i) a b c d))
        (u .snd a b c d) (v .snd a b c d)
    whole-square a b c d = subst
      (λ p → PathP (λ i → Diamond (p i)) (u .snd a b c d) (v .snd a b c d))
      (sym (fixed a b c d)) (λ i → h a b c d i .snd)
    equal : u ≡ v
    equal i = labels-path i , λ a b c d → whole-square a b c d i
