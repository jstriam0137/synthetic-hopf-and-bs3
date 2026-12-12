{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleFixedActionSquare where

-- Specialize the complete boundary action to fixed vertices.  The
-- composite boundary path is kept until its exact fixed-compose
-- correction cancels the substComposite reindexing witness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapActionProjection as Projection
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SubstCompositeReindexing as Reindex

private variable ℓX ℓY ℓZ : Level

-- Reindexing compares the direct transport with the change of marking
-- followed by the composite transport. Reverse both and paste on the left.
private
  reverse-reindex : ∀ {ℓ} {A : Type ℓ} {x y z w : A}
    (first : x ≡ y) (composite : z ≡ y) (correction : w ≡ z)
    {direct : w ≡ y} → direct ≡ correction ∙ composite
    → (first ∙ sym composite) ∙ sym correction ≡ first ∙ sym direct
  reverse-reindex first composite correction witness =
    sym (assoc first (sym composite) (sym correction))
      ∙ cong (first ∙_) (sym (symDistr correction composite) ∙ cong sym (sym witness))

  -- Once a square commutes for one choice of marking, a further change
  -- of marking acts only on its last edge.
  extend : ∀ {ℓ ℓ′} {A : Type ℓ} {B : Type ℓ′} (f : A → B)
    {a b c : A} {x : B} (start : x ≡ f a) (mark : a ≡ b) (tail : b ≡ c)
    {route : x ≡ f b} → start ∙ cong f mark ≡ route
    → start ∙ cong f (mark ∙ tail) ≡ route ∙ cong f tail
  extend f start mark tail first =
    cong (start ∙_) (congFunct f mark tail)
      ∙ assoc start (cong f mark) (cong f tail)
      ∙ cong (_∙ cong f tail) first

module North {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  (r : Bool → n ≡ s) (t : Bool → f n ≡ f s)
  (u : Bool → g (f n) ≡ g (f s))
  (p : (b : Bool) → cong f (r b) ≡ t b)
  (q : (b : Bool) → cong g (t b) ≡ u b)
  (c : T.Caps (T.fixed r)) where
  module P = Projection.North
  module C = P.Composition f g (T.fixed-path p) (T.fixed-path q) c

  mapped : (b : Bool) → cong (g ∘ f) (r b) ≡ cong g (t b)
  mapped b = cong (cong g) (p b)
  raw = R.map-square (g ∘ f) (c .fst .fst)
  adjust : T.post (g ∘ f) (T.fixed r) ≡ T.fixed u → P.Cell (T.fixed u)
  adjust h = P.change h raw

  sequential : E.mapped g (q true) (q false) (q true) (q false)
      (E.mapped f (p true) (p false) (p true) (p false) (c .fst .fst))
    ≡ E.change (mapped true ∙ q true) (mapped false ∙ q false)
      (mapped true ∙ q true) (mapped false ∙ q false) raw
  sequential = cong (E.change (q true) (q false) (q true) (q false))
      (E.map-change g (p true) (p false) (p true) (p false)
        (R.map-square f (c .fst .fst)))
    ∙ E.compose-change (mapped true) (mapped false) (mapped true) (mapped false)
      (q true) (q false) (q true) (q false) raw

  private
    first = cong (P.change (T.fixed-path q))
      (P.map-change g (T.fixed-path p) (R.map-square f (c .fst .fst)))
    composite = substComposite P.Cell (cong (T.post g) (T.fixed-path p))
      (T.fixed-path q) raw
    correction = cong adjust (congFunct T.fixed (funExt mapped) (funExt q))

  fixed : C.Step.square ∙ cong adjust (T.fixed-compose mapped q) ≡ sequential
  fixed = reverse-reindex first composite correction
    (Reindex.reindex T.fixed P.Cell (funExt mapped) (funExt q) raw)

  corrected : (v : (b : Bool) → cong (g ∘ f) (r b) ≡ u b)
    (h : (b : Bool) → mapped b ∙ q b ≡ v b)
    → C.Step.square ∙ cong adjust
      (T.fixed-compose mapped q ∙ cong T.fixed-path (funExt h))
    ≡ sequential
      ∙ (λ i → E.change (h true i) (h false i) (h true i) (h false i) raw)
  corrected v h = extend adjust C.Step.square (T.fixed-compose mapped q)
    (cong T.fixed-path (funExt h)) fixed

  -- Apply the comparison to any actual marking with this calibration.
  calibrated : (v : (b : Bool) → cong (g ∘ f) (r b) ≡ u b)
    (h : (b : Bool) → mapped b ∙ q b ≡ v b)
    (mark : cong (T.post g) (T.fixed-path p) ∙ T.fixed-path q ≡ T.fixed-path v)
    → mark ≡ T.fixed-compose mapped q ∙ cong T.fixed-path (funExt h)
    → C.Step.square ∙ cong adjust mark ≡ sequential
      ∙ (λ i → E.change (h true i) (h false i) (h true i) (h false i) raw)
  calibrated v h mark proof =
    cong (λ z → C.Step.square ∙ cong adjust z) proof ∙ corrected v h

module South {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  (r : Bool → n ≡ s) (t : Bool → f n ≡ f s)
  (u : Bool → g (f n) ≡ g (f s))
  (p : (b : Bool) → cong f (r b) ≡ t b)
  (q : (b : Bool) → cong g (t b) ≡ u b)
  (c : T.Caps (T.fixed r)) where
  module P = Projection.South
  module C = P.Composition f g (T.fixed-path p) (T.fixed-path q) c

  mapped : (b : Bool) → cong (g ∘ f) (r b) ≡ cong g (t b)
  mapped b = cong (cong g) (p b)
  raw = R.map-square (g ∘ f) (c .snd .fst)
  adjust : T.post (g ∘ f) (T.fixed r) ≡ T.fixed u → P.Cell (T.fixed u)
  adjust h = P.change h raw

  sequential : E.mapped g (q true) (q false) (q false) (q true)
      (E.mapped f (p true) (p false) (p false) (p true) (c .snd .fst))
    ≡ E.change (mapped true ∙ q true) (mapped false ∙ q false)
      (mapped false ∙ q false) (mapped true ∙ q true) raw
  sequential = cong (E.change (q true) (q false) (q false) (q true))
      (E.map-change g (p true) (p false) (p false) (p true)
        (R.map-square f (c .snd .fst)))
    ∙ E.compose-change (mapped true) (mapped false) (mapped false) (mapped true)
      (q true) (q false) (q false) (q true) raw

  private
    first = cong (P.change (T.fixed-path q))
      (P.map-change g (T.fixed-path p) (R.map-square f (c .snd .fst)))
    composite = substComposite P.Cell (cong (T.post g) (T.fixed-path p))
      (T.fixed-path q) raw
    correction = cong adjust (congFunct T.fixed (funExt mapped) (funExt q))

  fixed : C.Step.square ∙ cong adjust (T.fixed-compose mapped q) ≡ sequential
  fixed = reverse-reindex first composite correction
    (Reindex.reindex T.fixed P.Cell (funExt mapped) (funExt q) raw)

  corrected : (v : (b : Bool) → cong (g ∘ f) (r b) ≡ u b)
    (h : (b : Bool) → mapped b ∙ q b ≡ v b)
    → C.Step.square ∙ cong adjust
      (T.fixed-compose mapped q ∙ cong T.fixed-path (funExt h))
    ≡ sequential
      ∙ (λ i → E.change (h true i) (h false i) (h false i) (h true i) raw)
  corrected v h = extend adjust C.Step.square (T.fixed-compose mapped q)
    (cong T.fixed-path (funExt h)) fixed

  -- Apply the comparison to any actual marking with this calibration.
  calibrated : (v : (b : Bool) → cong (g ∘ f) (r b) ≡ u b)
    (h : (b : Bool) → mapped b ∙ q b ≡ v b)
    (mark : cong (T.post g) (T.fixed-path p) ∙ T.fixed-path q ≡ T.fixed-path v)
    → mark ≡ T.fixed-compose mapped q ∙ cong T.fixed-path (funExt h)
    → C.Step.square ∙ cong adjust mark ≡ sequential
      ∙ (λ i → E.change (h true i) (h false i) (h false i) (h true i) raw)
  calibrated v h mark proof =
    cong (λ z → C.Step.square ∙ cong adjust z) proof ∙ corrected v h
