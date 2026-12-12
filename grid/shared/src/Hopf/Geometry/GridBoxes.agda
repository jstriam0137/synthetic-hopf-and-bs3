{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridBoxes where

-- Ordinary downward closed rectangular regions in a finite cubical grid.
-- The mesh N and coordinate dimension n remain parameters.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
  using (_≤_; ≤-refl; zero-≤; ≤-trans; ≤-antisym; pred-≤-pred; <-irrefl; ≤Dec)
import Cubical.Data.FinData as F
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; Dec×)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridFinite using (all-fin-dec)

record Bounds (N : ℕ) : Type₀ where
  constructor bounds
  field
    lo hi : F.Fin (suc N)
    ordered : F.toℕ lo ≤ F.toℕ hi
open Bounds public

LineMember : {N : ℕ} → Bounds N → LineCell N → Type₀
LineMember b c = (F.toℕ (lo b) ≤ lower c) × (upper c ≤ F.toℕ (hi b))

line-member-prop : {N : ℕ} (b : Bounds N) (c : LineCell N) → isProp (LineMember b c)
line-member-prop b c = isProp× isProp≤ isProp≤
  where open import Cubical.Data.Nat.Order using (isProp≤)

line-member-dec : {N : ℕ} (b : Bounds N) (c : LineCell N) → Dec (LineMember b c)
line-member-dec b c = Dec× (≤Dec (F.toℕ (lo b)) (lower c)) (≤Dec (upper c) (F.toℕ (hi b)))

line-member-down : {N : ℕ} (b : Bounds N) {p q : LineCell N} →
  LineFace p q → LineMember b q → LineMember b p
line-member-down b h m =
  ≤-trans (fst m) (fst (line-face-bounds h)) ,
  ≤-trans (snd (line-face-bounds h)) (snd m)

Box : ℕ → ℕ → Type₀
Box N n = F.Fin n → Bounds N

Member : {N n : ℕ} → Box N n → Cell N n → Type₀
Member b p = (i : F.Fin _) → LineMember (b i) (coordinate p i)

member-prop : {N n : ℕ} (b : Box N n) (p : Cell N n) → isProp (Member b p)
member-prop b p = isPropΠ λ i → line-member-prop (b i) (coordinate p i)

member-dec : {N n : ℕ} (b : Box N n) (p : Cell N n) → Dec (Member b p)
member-dec b p = all-fin-dec _ (λ i → line-member-dec (b i) (coordinate p i))

member-down : {N n : ℕ} (b : Box N n) {p q : Cell N n} → Face p q → Member b q → Member b p
member-down b h m i = line-member-down (b i) (face-coordinate h i) (m i)

full-bounds : (N : ℕ) → Bounds N
full-bounds N = bounds F.zero (F.fromℕ N) zero-≤

point-bounds : {N : ℕ} → F.Fin (suc N) → Bounds N
point-bounds i = bounds i i ≤-refl

line-full : {N : ℕ} (p : LineCell N) → LineMember (full-bounds N) p
line-full {N} (vertex i) = zero-≤ ,
  subst (λ k → F.toℕ i ≤ k) (sym (F.toFromId N)) (pred-≤-pred (F.toℕ<n i))
line-full {N} (edge i) = zero-≤ ,
  subst (λ k → suc (F.toℕ i) ≤ k) (sym (F.toFromId N)) (F.toℕ<n i)

point-member-is-vertex : {N : ℕ} (i : F.Fin (suc N)) (p : LineCell N) →
  LineMember (point-bounds i) p → p ≡ vertex i
point-member-is-vertex i (vertex j) m = cong vertex (F.inj-toℕ (≤-antisym (snd m) (fst m)))
point-member-is-vertex i (edge j) m = Empty.rec (<-irrefl (≤-trans (snd m) (fst m)))

vertex-is-point-member : {N : ℕ} (i : F.Fin (suc N)) (p : LineCell N) →
  p ≡ vertex i → LineMember (point-bounds i) p
vertex-is-point-member i p h = subst (LineMember (point-bounds i)) (sym h) (≤-refl , ≤-refl)

data Side : Type₀ where
  low high : Side

endpoint : (N : ℕ) → Side → F.Fin (suc N)
endpoint N low = F.zero
endpoint N high = F.fromℕ N

data Mode : Type₀ where
  open-axis : Mode
  pin : Side → Mode

mode-bounds : (N : ℕ) → Mode → Bounds N
mode-bounds N open-axis = full-bounds N
mode-bounds N (pin s) = point-bounds (endpoint N s)

ModeMember : {N : ℕ} → Mode → LineCell N → Type₀
ModeMember open-axis p = Unit
ModeMember {N} (pin s) p = p ≡ vertex (endpoint N s)

mode-to-bounds : {N : ℕ} (m : Mode) (p : LineCell N) → ModeMember m p → LineMember (mode-bounds N m) p
mode-to-bounds open-axis p h = line-full p
mode-to-bounds {N} (pin s) p h = vertex-is-point-member (endpoint N s) p h

bounds-to-mode : {N : ℕ} (m : Mode) (p : LineCell N) → LineMember (mode-bounds N m) p → ModeMember m p
bounds-to-mode open-axis p h = tt
bounds-to-mode {N} (pin s) p h = point-member-is-vertex (endpoint N s) p h

Rectangle : ℕ → Type₀
Rectangle n = F.Fin n → Mode

rectangle-box : {n : ℕ} (N : ℕ) → Rectangle n → Box N n
rectangle-box N r i = mode-bounds N (r i)

RectangleMember : {N n : ℕ} → Rectangle n → Cell N n → Type₀
RectangleMember r p = (i : F.Fin _) → ModeMember (r i) (coordinate p i)

rectangle-to-box : {N n : ℕ} (r : Rectangle n) (p : Cell N n) →
  RectangleMember r p → Member (rectangle-box N r) p
rectangle-to-box r p h i = mode-to-bounds (r i) (coordinate p i) (h i)

box-to-rectangle : {N n : ℕ} (r : Rectangle n) (p : Cell N n) →
  Member (rectangle-box N r) p → RectangleMember r p
box-to-rectangle r p h i = bounds-to-mode (r i) (coordinate p i) (h i)

rectangle-down : {N n : ℕ} (r : Rectangle n) {p q : Cell N n} →
  Face p q → RectangleMember r q → RectangleMember r p
rectangle-down {N} r {p} {q} h m =
  box-to-rectangle r p (member-down (rectangle-box N r) h (rectangle-to-box r q m))

Facet : {N n : ℕ} → F.Fin n → Side → Cell N n → Type₀
Facet {N} i s p = coordinate p i ≡ vertex (endpoint N s)

facet-prop : {N n : ℕ} (i : F.Fin n) (s : Side) (p : Cell N n) → isProp (Facet i s p)
facet-prop {N} i s p = line-set N _ _

facet-dec : {N n : ℕ} (i : F.Fin n) (s : Side) (p : Cell N n) → Dec (Facet i s p)
facet-dec {N} i s p = line-discrete N (coordinate p i) (vertex (endpoint N s))

facet-down : {N n : ℕ} (i : F.Fin n) (s : Side) {p q : Cell N n} →
  Face p q → Facet i s q → Facet i s p
facet-down {N} i s {p} {q} h m =
  point-member-is-vertex (endpoint N s) (coordinate p i)
    (line-member-down (point-bounds (endpoint N s)) (face-coordinate h i)
      (vertex-is-point-member (endpoint N s) (coordinate q i) m))
