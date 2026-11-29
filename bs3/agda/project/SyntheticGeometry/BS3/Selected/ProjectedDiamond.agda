{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProjectedDiamond where

-- Longitude projection keeps the whole diamond.  Naturality below is an
-- equality of its full squares, with the literal meridian boundaries.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.JoinDiamond as Original

private
  variable ℓU ℓV ℓX ℓY ℓC ℓD : Level

data Corner : Type where
  AC BD BC AD : Corner

Four : (U : Type ℓU) (V : Type ℓV) → Type (ℓ-max ℓU ℓV)
Four U V = (U × U) × (V × V)

component : {C : Type ℓC} → Corner → Four C C → C
component AC x = x .fst .fst
component BD x = x .fst .snd
component BC x = x .snd .fst
component AD x = x .snd .snd

Diamond : {U : Type ℓU} {V : Type ℓV} → Four U V → Type (ℓ-max ℓU ℓV)
Diamond ((a , a′) , (b , b′)) =
  Square (J.push a b′) (sym (J.push a′ b)) (J.push a b) (sym (J.push a′ b′))

Packed : (U : Type ℓU) (V : Type ℓV) → Type (ℓ-max ℓU ℓV)
Packed U V = Σ (Four U V) Diamond

from-original : {U : Type ℓU} {V : Type ℓV}
  (a a′ : U) (b b′ : V) → Original.Shape.Diamond U V a a′ b b′ → Packed U V
from-original {U = U} {V = V} a a′ b b′ d =
  ((a , a′) , (b , b′)) , Original.Shape.square U V a a′ b b′ d

map : {U : Type ℓU} {V : Type ℓV} {X : Type ℓX} {Y : Type ℓY}
  (f : U → X) (g : V → Y) → Packed U V → Packed X Y
map f g (((a , a′) , (b , b′)) , sq) =
  ((f a , f a′) , (g b , g b′)) , (λ i j → J.join→ f g (sq i j))

Angles : (C : Type ℓC) → Type ℓC
Angles C = Four C C

SquareAt : {C : Type ℓC} → Angles C → Type ℓC
SquareAt ((ac , bd) , (bc , ad)) =
  Square (S.merid bc) (sym (S.merid ad)) (S.merid ac) (sym (S.merid bd))

Framed : (C : Type ℓC) → Type ℓC
Framed C = Σ (Angles C) SquareAt

draw : {U : Type ℓU} {V : Type ℓV} {C : Type ℓC}
  (longitude : U → V → C) → J.join U V → S.Susp C
draw longitude (J.inl a) = S.north
draw longitude (J.inr b) = S.south
draw longitude (J.push a b i) = S.merid (longitude a b) i

edge : {U : Type ℓU} {V : Type ℓV} {C : Type ℓC}
  (longitude : U → V → C) (a : U) (b : V)
  → cong (draw longitude) (J.push a b) ≡ S.merid (longitude a b)
edge longitude a b = refl

read-square : {U : Type ℓU} {V : Type ℓV} {C : Type ℓC}
  (longitude : U → V → C) → Packed U V → Framed C
read-square longitude (((a , a′) , (b , b′)) , sq) =
  ((longitude a b , longitude a′ b′) , (longitude a b′ , longitude a′ b)) ,
  (λ i j → draw longitude (sq i j))

send : {C : Type ℓC} {D : Type ℓD} → (C → D) → Framed C → Framed D
send t (((ac , bd) , (bc , ad)) , sq) =
  ((t ac , t bd) , (t bc , t ad)) , (λ i j → S.suspFun t (sq i j))

read-map : {U : Type ℓU} {V : Type ℓV} {X : Type ℓX} {Y : Type ℓY} {C : Type ℓC}
  (f : U → X) (g : V → Y) (longitude : X → Y → C) (s : Packed U V)
  → read-square longitude (map f g s) ≡ read-square (λ a b → longitude (f a) (g b)) s
read-map f g longitude (((a , a′) , (b , b′)) , sq) h =
  ((longitude (f a) (g b) , longitude (f a′) (g b′)) ,
   (longitude (f a) (g b′) , longitude (f a′) (g b))) ,
  (λ i j → natural (sq i j) h)
  where
  natural : (z : J.join _ _) → draw longitude (J.join→ f g z)
    ≡ draw (λ a b → longitude (f a) (g b)) z
  natural (J.inl a) = refl
  natural (J.inr b) = refl
  natural (J.push a b i) = refl

read-susp : {U : Type ℓU} {V : Type ℓV} {C : Type ℓC} {D : Type ℓD}
  (longitude : U → V → C) (t : C → D) (s : Packed U V)
  → send t (read-square longitude s) ≡ read-square (λ a b → t (longitude a b)) s
read-susp longitude t (((a , a′) , (b , b′)) , sq) h =
  ((t (longitude a b) , t (longitude a′ b′)) ,
   (t (longitude a b′) , t (longitude a′ b))) ,
  (λ i j → natural (sq i j) h)
  where
  natural : (z : J.join _ _) → S.suspFun t (draw longitude z)
    ≡ draw (λ a b → t (longitude a b)) z
  natural (J.inl a) = refl
  natural (J.inr b) = refl
  natural (J.push a b i) = refl
