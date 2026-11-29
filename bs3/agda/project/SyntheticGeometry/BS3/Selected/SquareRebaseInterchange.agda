{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseInterchange where

-- Four-edge presentation of the literal square rebasing calculus.  The
-- final Interchange type is an explicit higher obligation, not asserted
-- here.  All component witnesses use the existing transport definitions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E

private variable ℓX ℓY ℓZ : Level

data Edge : Type₀ where top bottom outgoing incoming : Edge
quad : {A : Type ℓX} → A → A → A → A → Edge → A
quad p q r t top = p
quad p q r t bottom = q
quad p q r t outgoing = r
quad p q r t incoming = t

Frame : {X : Type ℓX} → X → X → Type ℓX
Frame n s = Edge → n ≡ s
Fill : {X : Type ℓX} {n s : X} → Frame n s → Type ℓX
Fill u = R.Oriented (u top) (u bottom) (u outgoing) (u incoming)
map : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  → Frame n s → Frame (f n) (f s)
map f u edge = cong f (u edge)
change : {X : Type ℓX} {n s : X} {u v : Frame n s}
  → u ≡ v → Fill u → Fill v
change = subst Fill
read : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {u : Frame n s} {v : Frame (f n) (f s)}
  → map f u ≡ v → Fill u → Fill v
read f p z = change p (R.map-square f z)

compose-change : {X : Type ℓX} {n s : X} {u v w : Frame n s}
  (p : u ≡ v) (q : v ≡ w) (z : Fill u)
  → change q (change p z) ≡ change (p ∙ q) z
compose-change p q z = sym (substComposite Fill p q z)
map-change : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {u v : Frame n s} (p : u ≡ v) (z : Fill u)
  → R.map-square f (change p z) ≡ change (cong (map f) p) (R.map-square f z)
map-change f p z = sym (substCommSlice Fill (Fill ∘ map f)
  (λ _ → R.map-square f) p z)

-- These beta rules bind the presentation to the existing exact helpers.
change-quad : {X : Type ℓX} {n s : X} {p q r t p′ q′ r′ t′ : n ≡ s}
  (a : p ≡ p′) (b : q ≡ q′) (c : r ≡ r′) (d : t ≡ t′) (z : R.Oriented p q r t)
  → change (λ i → quad (a i) (b i) (c i) (d i)) z ≡ E.change a b c d z
change-quad a b c d z = refl
map-change-quad : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {p q r t p′ q′ r′ t′ : n ≡ s}
  (a : p ≡ p′) (b : q ≡ q′) (c : r ≡ r′) (d : t ≡ t′) (z : R.Oriented p q r t)
  → map-change f (λ i → quad (a i) (b i) (c i) (d i)) z ≡ E.map-change f a b c d z
map-change-quad f a b c d z = refl
compose-change-quad : {X : Type ℓX} {n s : X}
  {p q r t p′ q′ r′ t′ p″ q″ r″ t″ : n ≡ s}
  (a : p ≡ p′) (b : q ≡ q′) (c : r ≡ r′) (d : t ≡ t′)
  (a′ : p′ ≡ p″) (b′ : q′ ≡ q″) (c′ : r′ ≡ r″) (d′ : t′ ≡ t″)
  (z : R.Oriented p q r t)
  → compose-change (λ i → quad (a i) (b i) (c i) (d i))
      (λ i → quad (a′ i) (b′ i) (c′ i) (d′ i)) z
    ≡ E.compose-change a b c d a′ b′ c′ d′ z
compose-change-quad a b c d a′ b′ c′ d′ z = refl

slide : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : Frame n s} {y y′ : Frame (f n) (f s)}
  (u : x ≡ x′) (v : y ≡ y′) (i : map f x ≡ y) (j : map f x′ ≡ y′)
  → cong (map f) u ∙ j ≡ i ∙ v → (z : Fill x)
  → read f j (change u z) ≡ change v (read f i z)
slide f u v i j h z = cong (change j) (map-change f u z)
  ∙ compose-change (cong (map f) u) j (R.map-square f z)
  ∙ cong (λ p → change p (R.map-square f z)) h
  ∙ sym (compose-change i v (R.map-square f z))

chain : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {x : Frame n s} {y : Frame (f n) (f s)} {z : Frame (g (f n)) (g (f s))}
  → map f x ≡ y → map g y ≡ z → map (g ∘ f) x ≡ z
chain f g i j = cong (map g) i ∙ j
sequential : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {x : Frame n s} {y : Frame (f n) (f s)} {w : Frame (g (f n)) (g (f s))}
  (i : map f x ≡ y) (j : map g y ≡ w) (z : Fill x)
  → read g j (read f i z) ≡ read (g ∘ f) (chain f g i j) z
sequential f g i j z = cong (change j) (map-change g i (R.map-square f z))
  ∙ compose-change (cong (map g) i) j (R.map-square (g ∘ f) z)

module TwoMaps {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {x x′ : Frame n s} {y y′ : Frame (f n) (f s)}
  {z z′ : Frame (g (f n)) (g (f s))}
  (u : x ≡ x′) (v : y ≡ y′) (w : z ≡ z′)
  (i : map f x ≡ y) (i′ : map f x′ ≡ y′)
  (j : map g y ≡ z) (j′ : map g y′ ≡ z′)
  (h : cong (map f) u ∙ i′ ≡ i ∙ v)
  (k : cong (map g) v ∙ j′ ≡ j ∙ w) where

  pasted : cong (map (g ∘ f)) u ∙ chain f g i′ j′ ≡ chain f g i j ∙ w
  pasted = assoc (cong (map (g ∘ f)) u) (cong (map g) i′) j′
    ∙ cong (_∙ j′) (sym (congFunct (map g) (cong (map f) u) i′))
    ∙ cong (λ p → cong (map g) p ∙ j′) h
    ∙ cong (_∙ j′) (congFunct (map g) i v)
    ∙ sym (assoc (cong (map g) i) (cong (map g) v) j′)
    ∙ cong (cong (map g) i ∙_) k
    ∙ assoc (cong (map g) i) j w

  Interchange : (cell : Fill x) → Type ℓZ
  Interchange cell =
    (cong (read g j′) (slide f u v i i′ h cell)
      ∙ slide g v w j j′ k (read f i cell))
      ∙ cong (change w) (sequential f g i j cell)
    ≡ sequential f g i′ j′ (change u cell)
      ∙ slide (g ∘ f) u w (chain f g i j) (chain f g i′ j′) pasted cell
