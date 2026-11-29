{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleCapSquares where

-- Read the square components of a complete cap action, and change them
-- along prescribed paths while transporting the actual cap paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E

private variable ℓX ℓY : Level

North : {Y : Type ℓY} → T.Boundary Y → Type ℓY
North (n , s , p , q) = R.Oriented p q p q
South : {Y : Type ℓY} → T.Boundary Y → Type ℓY
South (n , s , p , q) = R.Oriented p q q p

north-action : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {n s : X} {r : Bool → n ≡ s} {t : Bool → f n ≡ f s}
  (p : (b : Bool) → cong f (r b) ≡ t b) (c : T.Caps (T.fixed r))
  → T.action f (T.fixed-path p) c .fst .fst
    ≡ E.mapped f (p true) (p false) (p true) (p false) (c .fst .fst)
north-action f {r = r} p c = sym (substCommSlice T.Caps North
  (λ z c → c .fst .fst) (T.fixed-path p) (T.map-caps f {z = T.fixed r} c))

south-action : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {n s : X} {r : Bool → n ≡ s} {t : Bool → f n ≡ f s}
  (p : (b : Bool) → cong f (r b) ≡ t b) (c : T.Caps (T.fixed r))
  → T.action f (T.fixed-path p) c .snd .fst
    ≡ E.mapped f (p true) (p false) (p false) (p true) (c .snd .fst)
south-action f {r = r} p c = sym (substCommSlice T.Caps South
  (λ z c → c .snd .fst) (T.fixed-path p) (T.map-caps f {z = T.fixed r} c))

replace : {Y : Type ℓY} {z : T.Boundary Y} (c : T.Caps z)
  {n : North z} {s : South z}
  → c .fst .fst ≡ n → c .snd .fst ≡ s → T.Caps z
replace c {n} {s} p q = (n , sym p ∙ c .fst .snd) , (s , sym q ∙ c .snd .snd)

replacement : {Y : Type ℓY} {z : T.Boundary Y} (c : T.Caps z)
  {n : North z} {s : South z}
  (p : c .fst .fst ≡ n) (q : c .snd .fst ≡ s) → c ≡ replace c p q
replacement c p q t .fst .fst = p t
replacement c p q t .fst .snd = compPath→Square
  (compPathl-cancel p (c .fst .snd) ∙ rUnit (c .fst .snd)) t
replacement c p q t .snd .fst = q t
replacement c p q t .snd .snd = compPath→Square
  (compPathl-cancel q (c .snd .snd) ∙ rUnit (c .snd .snd)) t
