{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.StarSymmetry where

-- Axis swaps and one sign change act directly on coordinate labels.
-- The numeric names remain the exact patterns of that presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Data.Sigma
open import SyntheticGeometry.Octahedral.SignedFlags using (Axis; x₀; x₁; x₂)
import SyntheticGeometry.Octahedral.FlagCoordinates as C
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.NumericPresentation as N

data Generator : Type where
  xy yz flip-x : Generator

private
  axis-action : Generator → Axis → Axis
  axis-action xy x₀ = x₁
  axis-action xy x₁ = x₀
  axis-action xy x₂ = x₂
  axis-action yz x₀ = x₀
  axis-action yz x₁ = x₂
  axis-action yz x₂ = x₁
  axis-action flip-x m = m

  sign-action : Generator → Axis → Bool → Bool
  sign-action xy m b = b
  sign-action yz m b = b
  sign-action flip-x x₀ b = not b
  sign-action flip-x x₁ b = b
  sign-action flip-x x₂ b = b

  pair-action : Generator → Axis → Bool × Bool → Bool × Bool
  pair-action xy x₀ (a , b) = a , b
  pair-action xy x₁ (a , b) = a , b
  pair-action xy x₂ (a , b) = b , a
  pair-action yz x₀ (a , b) = b , a
  pair-action yz x₁ (a , b) = a , b
  pair-action yz x₂ (a , b) = a , b
  pair-action flip-x x₀ (a , b) = a , b
  pair-action flip-x x₁ (a , b) = not a , b
  pair-action flip-x x₂ (a , b) = not a , b

  bits-action : Generator → C.Bits → C.Bits
  bits-action xy (a , b , c) = b , a , c
  bits-action yz (a , b , c) = a , c , b
  bits-action flip-x (a , b , c) = not a , b , c

  side-action : Generator → Axis → Bool → Bool
  side-action xy x₀ b = b
  side-action xy x₁ b = b
  side-action xy x₂ b = not b
  side-action yz x₀ b = not b
  side-action yz x₁ b = b
  side-action yz x₂ b = b
  side-action flip-x m b = b

  not-twice : (b : Bool) → not (not b) ≡ b
  not-twice false = refl
  not-twice true = refl

  axis-twice : (g : Generator) (m : Axis) → axis-action g (axis-action g m) ≡ m
  axis-twice xy x₀ = refl
  axis-twice xy x₁ = refl
  axis-twice xy x₂ = refl
  axis-twice yz x₀ = refl
  axis-twice yz x₁ = refl
  axis-twice yz x₂ = refl
  axis-twice flip-x m = refl

  sign-twice : (g : Generator) (m : Axis) (b : Bool)
    → sign-action g (axis-action g m) (sign-action g m b) ≡ b
  sign-twice xy m b = refl
  sign-twice yz m b = refl
  sign-twice flip-x x₀ b = not-twice b
  sign-twice flip-x x₁ b = refl
  sign-twice flip-x x₂ b = refl

  pair-twice : (g : Generator) (m : Axis) (p : Bool × Bool)
    → pair-action g (axis-action g m) (pair-action g m p) ≡ p
  pair-twice xy x₀ (a , b) = refl
  pair-twice xy x₁ (a , b) = refl
  pair-twice xy x₂ (a , b) = refl
  pair-twice yz x₀ (a , b) = refl
  pair-twice yz x₁ (a , b) = refl
  pair-twice yz x₂ (a , b) = refl
  pair-twice flip-x x₀ (a , b) = refl
  pair-twice flip-x x₁ (a , b) i = not-twice a i , b
  pair-twice flip-x x₂ (a , b) i = not-twice a i , b

  bits-twice : (g : Generator) (f : C.Bits) → bits-action g (bits-action g f) ≡ f
  bits-twice xy (a , b , c) = refl
  bits-twice yz (a , b , c) = refl
  bits-twice flip-x (a , b , c) i = not-twice a i , b , c

  side-twice : (g : Generator) (m : Axis) (b : Bool)
    → side-action g (axis-action g m) (side-action g m b) ≡ b
  side-twice xy x₀ b = refl
  side-twice xy x₁ b = refl
  side-twice xy x₂ b = not-twice b
  side-twice yz x₀ b = not-twice b
  side-twice yz x₁ b = refl
  side-twice yz x₂ b = refl
  side-twice flip-x m b = refl

action0 : Generator → N.Vertex → N.Vertex
action0 g (C.corner m b) = C.corner (axis-action g m) (sign-action g m b)
action0 g (C.midpoint m a b) = C.midpoint (axis-action g m) (p .fst) (p .snd)
  where p = pair-action g m (a , b)
action0 g (C.facepoint f) = C.facepoint (bits-action g f)

action0-twice : (g : Generator) (a : N.Vertex) → action0 g (action0 g a) ≡ a
action0-twice g (C.corner m b) i = C.corner (axis-twice g m i) (sign-twice g m b i)
action0-twice g (C.midpoint m a b) i = C.midpoint (axis-twice g m i) (p i .fst) (p i .snd)
  where p = pair-twice g m (a , b)
action0-twice g (C.facepoint f) i = C.facepoint (bits-twice g f i)

permutation0 : Generator → N.Vertex ≃ N.Vertex
permutation0 g = isoToEquiv (iso (action0 g) (action0 g) (action0-twice g) (action0-twice g))

action1 : Generator → N.Edge → N.Edge
action1 g (C.corner-mid m a b s) =
  C.corner-mid (axis-action g m) (p .fst) (p .snd) (side-action g m s)
  where p = pair-action g m (a , b)
action1 g (C.mid-face f m) = C.mid-face (bits-action g f) (axis-action g m)
action1 g (C.corner-face f m) = C.corner-face (bits-action g f) (axis-action g m)

action1-twice : (g : Generator) (a : N.Edge) → action1 g (action1 g a) ≡ a
action1-twice g (C.corner-mid m a b s) i =
  C.corner-mid (axis-twice g m i) (p i .fst) (p i .snd) (side-twice g m s i)
  where p = pair-twice g m (a , b)
action1-twice g (C.mid-face f m) i = C.mid-face (bits-twice g f i) (axis-twice g m i)
action1-twice g (C.corner-face f m) i = C.corner-face (bits-twice g f i) (axis-twice g m i)

permutation1 : Generator → N.Edge ≃ N.Edge
permutation1 g = isoToEquiv (iso (action1 g) (action1 g) (action1-twice g) (action1-twice g))

action2 : Generator → N.Triangle → N.Triangle
action2 g (C.flag f m s) = C.flag (bits-action g f) (axis-action g m) (side-action g m s)

action2-twice : (g : Generator) (a : N.Triangle) → action2 g (action2 g a) ≡ a
action2-twice g (C.flag f m s) i =
  C.flag (bits-twice g f i) (axis-twice g m i) (side-twice g m s i)

permutation2 : Generator → N.Triangle ≃ N.Triangle
permutation2 g = isoToEquiv (iso (action2 g) (action2 g) (action2-twice g) (action2-twice g))

relabelling : Generator → P.Relabelling N.presentation N.presentation
P.Relabelling.vertices (relabelling g) = permutation0 g
P.Relabelling.edges (relabelling g) = permutation1 g
P.Relabelling.triangles (relabelling g) = permutation2 g
P.Relabelling.source-natural (relabelling xy) (C.corner-mid x₀ a b false) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-mid x₀ a b true) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-mid x₁ a b false) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-mid x₁ a b true) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-mid x₂ a b false) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-mid x₂ a b true) = refl
P.Relabelling.source-natural (relabelling xy) (C.mid-face (a , b , c) x₀) = refl
P.Relabelling.source-natural (relabelling xy) (C.mid-face (a , b , c) x₁) = refl
P.Relabelling.source-natural (relabelling xy) (C.mid-face (a , b , c) x₂) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-face (a , b , c) x₀) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-face (a , b , c) x₁) = refl
P.Relabelling.source-natural (relabelling xy) (C.corner-face (a , b , c) x₂) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-mid x₀ a b false) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-mid x₀ a b true) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-mid x₁ a b false) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-mid x₁ a b true) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-mid x₂ a b false) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-mid x₂ a b true) = refl
P.Relabelling.source-natural (relabelling yz) (C.mid-face (a , b , c) x₀) = refl
P.Relabelling.source-natural (relabelling yz) (C.mid-face (a , b , c) x₁) = refl
P.Relabelling.source-natural (relabelling yz) (C.mid-face (a , b , c) x₂) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-face (a , b , c) x₀) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-face (a , b , c) x₁) = refl
P.Relabelling.source-natural (relabelling yz) (C.corner-face (a , b , c) x₂) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-mid x₀ a b false) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-mid x₀ a b true) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-mid x₁ a b false) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-mid x₁ a b true) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-mid x₂ a b false) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-mid x₂ a b true) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.mid-face (a , b , c) x₀) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.mid-face (a , b , c) x₁) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.mid-face (a , b , c) x₂) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-face (a , b , c) x₀) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-face (a , b , c) x₁) = refl
P.Relabelling.source-natural (relabelling flip-x) (C.corner-face (a , b , c) x₂) = refl
P.Relabelling.target-natural (relabelling g) (C.corner-mid m a b s) = refl
P.Relabelling.target-natural (relabelling g) (C.mid-face f m) = refl
P.Relabelling.target-natural (relabelling g) (C.corner-face f m) = refl
P.Relabelling.first-natural (relabelling xy) (C.flag (a , b , c) x₀ s) = refl
P.Relabelling.first-natural (relabelling xy) (C.flag (a , b , c) x₁ s) = refl
P.Relabelling.first-natural (relabelling xy) (C.flag (a , b , c) x₂ s) = refl
P.Relabelling.first-natural (relabelling yz) (C.flag (a , b , c) x₀ s) = refl
P.Relabelling.first-natural (relabelling yz) (C.flag (a , b , c) x₁ s) = refl
P.Relabelling.first-natural (relabelling yz) (C.flag (a , b , c) x₂ s) = refl
P.Relabelling.first-natural (relabelling flip-x) (C.flag (a , b , c) x₀ s) = refl
P.Relabelling.first-natural (relabelling flip-x) (C.flag (a , b , c) x₁ s) = refl
P.Relabelling.first-natural (relabelling flip-x) (C.flag (a , b , c) x₂ s) = refl
P.Relabelling.last-natural (relabelling g) (C.flag f m s) = refl
P.Relabelling.long-natural (relabelling xy) (C.flag f x₀ false) = refl
P.Relabelling.long-natural (relabelling xy) (C.flag f x₀ true) = refl
P.Relabelling.long-natural (relabelling xy) (C.flag f x₁ false) = refl
P.Relabelling.long-natural (relabelling xy) (C.flag f x₁ true) = refl
P.Relabelling.long-natural (relabelling xy) (C.flag f x₂ false) = refl
P.Relabelling.long-natural (relabelling xy) (C.flag f x₂ true) = refl
P.Relabelling.long-natural (relabelling yz) (C.flag f x₀ false) = refl
P.Relabelling.long-natural (relabelling yz) (C.flag f x₀ true) = refl
P.Relabelling.long-natural (relabelling yz) (C.flag f x₁ false) = refl
P.Relabelling.long-natural (relabelling yz) (C.flag f x₁ true) = refl
P.Relabelling.long-natural (relabelling yz) (C.flag f x₂ false) = refl
P.Relabelling.long-natural (relabelling yz) (C.flag f x₂ true) = refl
P.Relabelling.long-natural (relabelling flip-x) (C.flag f x₀ false) = refl
P.Relabelling.long-natural (relabelling flip-x) (C.flag f x₀ true) = refl
P.Relabelling.long-natural (relabelling flip-x) (C.flag f x₁ false) = refl
P.Relabelling.long-natural (relabelling flip-x) (C.flag f x₁ true) = refl
P.Relabelling.long-natural (relabelling flip-x) (C.flag f x₂ false) = refl
P.Relabelling.long-natural (relabelling flip-x) (C.flag f x₂ true) = refl

move : Generator → N.presentation ≡ N.presentation
move g = P.presentation-path (relabelling g) N.set-vertices

marked-move : (g : Generator) (v : N.Vertex)
  → Path (Σ[ F ∈ P.Presentation ℓ-zero ] P.Presentation.Vertex F)
      (N.presentation , v) (N.presentation , action0 g v)
marked-move g v i = move g i , ua-gluePt (permutation0 g) i v

module Induction {ℓ : Level} (Q : (F : P.Presentation ℓ-zero) → P.Presentation.Vertex F → Type ℓ) where
  step : (g : Generator) (v : N.Vertex) → Q N.presentation (action0 g v) → Q N.presentation v
  step g v = subst (λ z → Q (z .fst) (z .snd)) (sym (marked-move g v))

  induction : Q N.presentation N.V-v01 → Q N.presentation N.V-e011 → Q N.presentation N.V-f111
    → (v : N.Vertex) → Q N.presentation v
  induction corner middle face N.V-v00 = (step flip-x N.V-v00 corner)
  induction corner middle face N.V-v01 = corner
  induction corner middle face N.V-v10 = (step xy N.V-v10 (step flip-x N.V-v00 corner))
  induction corner middle face N.V-v11 = (step xy N.V-v11 corner)
  induction corner middle face N.V-v20 = (step yz N.V-v20 (step xy N.V-v10 (step flip-x N.V-v00 corner)))
  induction corner middle face N.V-v21 = (step yz N.V-v21 (step xy N.V-v11 corner))
  induction corner middle face N.V-e000 = (step xy N.V-e000 (step yz N.V-e100 (step flip-x N.V-e200 (step xy N.V-e210 (step yz N.V-e201 (step flip-x N.V-e101 (step xy N.V-e111 middle)))))))
  induction corner middle face N.V-e001 = (step xy N.V-e001 (step flip-x N.V-e101 (step xy N.V-e111 middle)))
  induction corner middle face N.V-e010 = (step yz N.V-e010 (step xy N.V-e001 (step flip-x N.V-e101 (step xy N.V-e111 middle))))
  induction corner middle face N.V-e011 = middle
  induction corner middle face N.V-e100 = (step yz N.V-e100 (step flip-x N.V-e200 (step xy N.V-e210 (step yz N.V-e201 (step flip-x N.V-e101 (step xy N.V-e111 middle))))))
  induction corner middle face N.V-e101 = (step flip-x N.V-e101 (step xy N.V-e111 middle))
  induction corner middle face N.V-e110 = (step xy N.V-e110 (step yz N.V-e010 (step xy N.V-e001 (step flip-x N.V-e101 (step xy N.V-e111 middle)))))
  induction corner middle face N.V-e111 = (step xy N.V-e111 middle)
  induction corner middle face N.V-e200 = (step flip-x N.V-e200 (step xy N.V-e210 (step yz N.V-e201 (step flip-x N.V-e101 (step xy N.V-e111 middle)))))
  induction corner middle face N.V-e201 = (step yz N.V-e201 (step flip-x N.V-e101 (step xy N.V-e111 middle)))
  induction corner middle face N.V-e210 = (step xy N.V-e210 (step yz N.V-e201 (step flip-x N.V-e101 (step xy N.V-e111 middle))))
  induction corner middle face N.V-e211 = (step yz N.V-e211 (step xy N.V-e111 middle))
  induction corner middle face N.V-f000 = (step flip-x N.V-f000 (step xy N.V-f100 (step yz N.V-f010 (step flip-x N.V-f001 (step xy N.V-f101 (step flip-x N.V-f011 face))))))
  induction corner middle face N.V-f100 = (step xy N.V-f100 (step yz N.V-f010 (step flip-x N.V-f001 (step xy N.V-f101 (step flip-x N.V-f011 face)))))
  induction corner middle face N.V-f010 = (step yz N.V-f010 (step flip-x N.V-f001 (step xy N.V-f101 (step flip-x N.V-f011 face))))
  induction corner middle face N.V-f110 = (step yz N.V-f110 (step xy N.V-f101 (step flip-x N.V-f011 face)))
  induction corner middle face N.V-f001 = (step flip-x N.V-f001 (step xy N.V-f101 (step flip-x N.V-f011 face)))
  induction corner middle face N.V-f101 = (step xy N.V-f101 (step flip-x N.V-f011 face))
  induction corner middle face N.V-f011 = (step flip-x N.V-f011 face)
  induction corner middle face N.V-f111 = face
