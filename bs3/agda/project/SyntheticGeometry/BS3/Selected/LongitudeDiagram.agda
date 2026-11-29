{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.LongitudeDiagram where

-- A full longitude diagram contains the four three-variable phase labels
-- and every four-variable square.  Equality is descended from complete
-- framed comparisons; no square is erased or replaced by a truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Truncation as T
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.Join2 as J2
open import SyntheticGeometry.BS3.Selected.ProjectedDiamond
  using (Corner; AC; BD; BC; AD; Four; component; SquareAt; Framed)

private
  variable ℓ ℓX : Level

four-paths-equal : {C : Type ℓ} {x y : Four C C} (p q : x ≡ y)
  → ((k : Corner) → cong (component k) p ≡ cong (component k) q) → p ≡ q
four-paths-equal p q h j i =
  ((h AC j i , h BD j i) , (h BC j i , h AD j i))

set-constant : {C : Type ℓ} (point : C) → isConnected 2 C
  → {X : Type ℓX} → isSet X → (f : C → X) → (x : C) → f point ≡ f x
set-constant point connected set-X f x = cong (T.rec set-X f)
  (sym (connected .snd T.∣ point ∣ₕ) ∙ connected .snd T.∣ x ∣ₕ)

module Shape (C : Type ℓ) where
  Labels : Type ℓ
  Labels = Corner × (C × (C × C)) → C

  angles : Labels → C → C → C → C → Four C C
  angles l a b c d =
    ((l (AC , a , b , c) , l (BD , a , b , d)) ,
     (l (BC , a , c , d) , l (AD , b , c , d)))

  Filled : Labels → Type ℓ
  Filled l = (a b c d : C) → SquareAt (angles l a b c d)

  Diagram : Type ℓ
  Diagram = Σ Labels Filled

  frame : Diagram → C → C → C → C → Framed C
  frame u a b c d = angles (u .fst) a b c d , u .snd a b c d

  data-of : Diagram → J2.Data C C C C (S.Susp C)
  data-of u .J2.Data.ll a c = S.north
  data-of u .J2.Data.lr a d = S.south
  data-of u .J2.Data.rl b c = S.south
  data-of u .J2.Data.rr b d = S.north
  data-of u .J2.Data.left-edge a c d = S.merid (u .fst (BC , a , c , d))
  data-of u .J2.Data.right-edge b c d = sym (S.merid (u .fst (AD , b , c , d)))
  data-of u .J2.Data.lower-edge c a b = S.merid (u .fst (AC , a , b , c))
  data-of u .J2.Data.upper-edge d a b = sym (S.merid (u .fst (BD , a , b , d)))
  data-of u .J2.Data.interchange a b c d = u .snd a b c d

  module Descent (point : C) (connected : isConnected 2 C) (groupoid : isGroupoid C)
    (u v : Diagram) (h : (a b c d : C) → frame u a b c d ≡ frame v a b c d) where
    moves : (a b c d : C) → angles (u .fst) a b c d ≡ angles (v .fst) a b c d
    moves a b c d = cong fst (h a b c d)

    at-label : (w : Corner × (C × (C × C))) → u .fst w ≡ v .fst w
    at-label (AC , a , b , c) = cong (component AC) (moves a b c point)
    at-label (BD , a , b , d) = cong (component BD) (moves a b point d)
    at-label (BC , a , c , d) = cong (component BC) (moves a point c d)
    at-label (AD , b , c , d) = cong (component AD) (moves point b c d)

    labels-path : u .fst ≡ v .fst
    labels-path = funExt at-label

    fixed : (a b c d : C)
      → cong (λ l → angles l a b c d) labels-path ≡ moves a b c d
    fixed a b c d = four-paths-equal _ _ each
      where
      each : (k : Corner)
        → cong (component k) (cong (λ l → angles l a b c d) labels-path)
          ≡ cong (component k) (moves a b c d)
      each AC = set-constant point connected (groupoid _ _)
        (λ z → cong (component AC) (moves a b c z)) d
      each BD = set-constant point connected (groupoid _ _)
        (λ z → cong (component BD) (moves a b z d)) c
      each BC = set-constant point connected (groupoid _ _)
        (λ z → cong (component BC) (moves a z c d)) b
      each AD = set-constant point connected (groupoid _ _)
        (λ z → cong (component AD) (moves z b c d)) a

    whole-square : (a b c d : C)
      → PathP (λ i → SquareAt (angles (labels-path i) a b c d))
        (u .snd a b c d) (v .snd a b c d)
    whole-square a b c d = subst
      (λ p → PathP (λ i → SquareAt (p i)) (u .snd a b c d) (v .snd a b c d))
      (sym (fixed a b c d)) (λ i → h a b c d i .snd)

    equal : u ≡ v
    equal i = labels-path i , λ a b c d → whole-square a b c d i
