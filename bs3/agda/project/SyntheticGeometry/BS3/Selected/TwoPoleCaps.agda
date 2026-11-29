{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleCaps where

-- The two endpoint squares together with their full contraction paths.
-- Mapping, rebasing, and extraction retain both components of each
-- square/cap pair; fixed square path spaces are never truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.ConeReader as Reader

private variable ℓX ℓY ℓZ : Level

Boundary : (Y : Type ℓY) → Type ℓY
Boundary Y = Σ Y (λ n → Σ Y (λ s → (n ≡ s) × (n ≡ s)))

Caps : {Y : Type ℓY} → Boundary Y → Type ℓY
Caps (n , s , p , q) =
  (Σ (R.Oriented p q p q) (λ v → v ≡ R.vertical p q))
  × (Σ (R.Oriented p q q p) (λ h → h ≡ R.horizontal p q))

post : {X : Type ℓX} {Y : Type ℓY} → (X → Y) → Boundary X → Boundary Y
post f (n , s , p , q) = f n , f s , cong f p , cong f q

fixed : {Y : Type ℓY} {n s : Y} → (Bool → n ≡ s) → Boundary Y
fixed {n = n} {s = s} r = n , s , r true , r false

fixed-path : {Y : Type ℓY} {n s : Y} {r t : Bool → n ≡ s}
  → ((b : Bool) → r b ≡ t b) → fixed r ≡ fixed t
fixed-path p = cong fixed (funExt p)

fixed-compose : {Y : Type ℓY} {n s : Y} {r t u : Bool → n ≡ s}
  (p : (b : Bool) → r b ≡ t b) (q : (b : Bool) → t b ≡ u b)
  → fixed-path p ∙ fixed-path q ≡ fixed-path (λ b → p b ∙ q b)
fixed-compose p q = sym (congFunct fixed (funExt p) (funExt q))

post-fixed-path : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {n s : X} {r t : Bool → n ≡ s} (p : (b : Bool) → r b ≡ t b)
  → cong (post f) (fixed-path p) ≡ fixed-path (λ b → cong (cong f) (p b))
post-fixed-path f p = refl

map-caps : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {z : Boundary X}
  → Caps z → Caps (post f z)
map-caps f {n , s , p , q} c .fst .fst = R.map-square f (c .fst .fst)
map-caps f {n , s , p , q} c .fst .snd = cong (R.map-square f) (c .fst .snd)
  ∙ R.Mapping.vertical-cap f p q
map-caps f {n , s , p , q} c .snd .fst = R.map-square f (c .snd .fst)
map-caps f {n , s , p , q} c .snd .snd = cong (R.map-square f) (c .snd .snd)
  ∙ R.Mapping.horizontal-cap f p q

private
  compose-cap : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
    (f : X → Y) (g : Y → Z) {x x′ : X} {y : Y} {z : Z}
    (p : x ≡ x′) (e : f x′ ≡ y) (e′ : g y ≡ z) (e″ : g (f x′) ≡ z)
    → cong g e ∙ e′ ≡ e″
    → cong g (cong f p ∙ e) ∙ e′ ≡ cong (g ∘ f) p ∙ e″
  compose-cap f g p e e′ e″ h = cong (_∙ e′) (congFunct g (cong f p) e)
    ∙ sym (assoc (cong (g ∘ f) p) (cong g e) e′)
    ∙ cong (cong (g ∘ f) p ∙_) h

map-compose : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {z : Boundary X} (c : Caps z)
  → map-caps g (map-caps f c) ≡ map-caps (g ∘ f) c
map-compose f g {n , s , p , q} c i .fst .fst = R.map-square (g ∘ f) (c .fst .fst)
map-compose f g {n , s , p , q} c i .fst .snd = compose-cap
  (R.map-square f) (R.map-square g) (c .fst .snd)
  (R.Mapping.vertical-cap f p q)
  (R.Mapping.vertical-cap g (cong f p) (cong f q))
  (R.Mapping.vertical-cap (g ∘ f) p q) (R.Composition.vertical-compose f g p q) i
map-compose f g {n , s , p , q} c i .snd .fst = R.map-square (g ∘ f) (c .snd .fst)
map-compose f g {n , s , p , q} c i .snd .snd = compose-cap
  (R.map-square f) (R.map-square g) (c .snd .snd)
  (R.Mapping.horizontal-cap f p q)
  (R.Mapping.horizontal-cap g (cong f p) (cong f q))
  (R.Mapping.horizontal-cap (g ∘ f) p q) (R.Composition.horizontal-compose f g p q) i

map-subst : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {z z′ : Boundary X} (p : z ≡ z′) (c : Caps z)
  → map-caps f (subst Caps p c) ≡ subst Caps (cong (post f) p) (map-caps f c)
map-subst f {z} p c = J
  (λ z′ p → map-caps f (subst Caps p c)
    ≡ subst Caps (cong (post f) p) (map-caps f c))
  (cong (map-caps f) (transportRefl c) ∙ sym (transportRefl (map-caps f c))) p

action : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {z : Boundary X} {w : Boundary Y} → post f z ≡ w → Caps z → Caps w
action f p c = subst Caps p (map-caps f c)

action-compose : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {z : Boundary X} {w : Boundary Y} {v : Boundary Z}
  (p : post f z ≡ w) (q : post g w ≡ v) (c : Caps z)
  → action g q (action f p c)
    ≡ action (g ∘ f) (cong (post g) p ∙ q) c
action-compose f g p q c = cong (subst Caps q) (map-subst g p (map-caps f c))
  ∙ sym (substComposite Caps (cong (post g) p) q (map-caps g (map-caps f c)))
  ∙ cong (subst Caps (cong (post g) p ∙ q)) (map-compose f g c)

boundary : {Y : Type ℓY} → Reader.Observation Y → Boundary Y
boundary (n , s , leg) = n , s , leg S.north , leg S.south

extract : {Y : Type ℓY} {z : Reader.Observation Y} → Reader.Panels z → Caps (boundary z)
extract u = (u .fst S.north , u .snd .fst) , (u .fst S.south , u .snd .snd)

extract-map : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {z : Reader.Observation X} (u : Reader.Panels z)
  → extract {z = Reader.post f z} (Reader.map-panel f {z = z} u)
    ≡ map-caps f (extract {z = z} u)
extract-map f u = refl

extract-subst : {Y : Type ℓY} {z z′ : Reader.Observation Y}
  (p : z ≡ z′) (u : Reader.Panels z)
  → extract {z = z′} (subst Reader.Panels p u)
    ≡ subst Caps (cong boundary p) (extract {z = z} u)
extract-subst p u = sym (substCommSlice Reader.Panels (Caps ∘ boundary)
  (λ z → extract {z = z}) p u)

extract-action : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {z : Reader.Observation X} {w : Reader.Observation Y}
  (p : Reader.post f z ≡ w) (u : Reader.Panels z)
  → extract {z = w} (subst Reader.Panels p (Reader.map-panel f {z = z} u))
    ≡ action f (cong boundary p) (extract {z = z} u)
extract-action f {z = z} p u = extract-subst p (Reader.map-panel f {z = z} u)
