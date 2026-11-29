{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierLongitude where

-- Exact normalized reading of a full selected carrier column.  The
-- literal refl-prefix and both pair-edge congFunct calibrations remain
-- explicit.  No two-dimensional path is discarded or made proof-irrelevant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.ColumnLongitude as Longitude
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges
import SyntheticGeometry.BS3.Selected.UnitPrefix as Prefix

private variable ℓA ℓX ℓY : Level

-- A generic operation on complete Shape/Column data.  Applying it to a
-- dependent path of columns automatically retains every moving boundary.
read : {A : Type ℓA} {X : Type ℓX} {d : O.Shape A X}
  (c : O.Column d) (a b : A)
  → R.Oriented (sym (O.Shape.left d a)) (O.Shape.left d b)
      (O.pair (O.Shape.outgoing d a) (O.Shape.outgoing d b))
      (sym (O.pair (O.Shape.incoming d a) (O.Shape.incoming d b)))
read c a b i j = O.read c a b j (~ i)

read-map : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) {d : O.Shape A X} (c : O.Column d) (a b : A)
  → PathP (λ t → R.Oriented
      (sym (cong f (O.Shape.left d a))) (cong f (O.Shape.left d b))
      (O.pair-map f (O.Shape.outgoing d a) (O.Shape.outgoing d b) t)
      (sym (O.pair-map f (O.Shape.incoming d a) (O.Shape.incoming d b) t)))
      (R.map-square f (read c a b)) (read (O.map-column f c) a b)
read-map f c a b t i j = O.read-map f c a b t j (~ i)

module Construction (input : Signed.Info not) (B : Type₀) where
  module P = Sweep.Motion Bool not (input .fst) B
    using (Q; Sphere; plane; mirror; shape; columns; sweep)
  module Literal = Signed.Literal input B
    using (move; raw; native; at-north; moved-pole; selected-pole)
  module L = Longitude.Motion not P.mirror
    (λ a → cong P.plane (input .fst (J.inl a)))
    using (module Columns)
  module C = L.Columns P.columns
    using (sweep; incoming; outgoing; raw; backward)

  sweep-comparison : (x : P.Sphere) → P.sweep x ≡ C.sweep x
  sweep-comparison (J.inl a) = refl
  sweep-comparison (J.inr q) = refl
  sweep-comparison (J.push a q i) = refl

  strip-prefix : (x : P.Sphere) → Literal.move x ≡ C.sweep x
  strip-prefix x = Prefix.discard (P.sweep x) ∙ sweep-comparison x

  module At (q : P.Q) where
    north-prefix = cong sym (strip-prefix (J.inl true))
    south-prefix = strip-prefix (J.inl false)

    sweep-raw : R.Oriented
      (sym (C.sweep (J.inl true))) (C.sweep (J.inl false))
      (U.arc q) (sym (cong (J.join→ not P.mirror) (U.arc q)))
    sweep-raw i j = C.sweep (U.arc q j) (~ i)

    prefix-cube : PathP (λ t → R.Oriented (north-prefix t) (south-prefix t)
        (U.arc q) (sym (cong (J.join→ not P.mirror) (U.arc q))))
      (Literal.raw q) sweep-raw
    prefix-cube t i j = strip-prefix (U.arc q j) t (~ i)

    outgoing = C.outgoing true false q
    incoming = cong sym (C.incoming true false q)

    column-cube : PathP (λ t → R.Oriented
        (sym (C.sweep (J.inl true))) (C.sweep (J.inl false))
        (outgoing t) (incoming t))
      sweep-raw (read (P.columns q) true false)
    column-cube t i j = C.backward true false q t j i

    ColumnSquare : Type₀
    ColumnSquare = R.Oriented
      (sym (C.sweep (J.inl true))) (C.sweep (J.inl false))
      (U.arc q)
      (sym (J.push false (P.mirror q) ∙ sym (J.push true (P.mirror q))))

    back-to-native : ColumnSquare → R.Oriented
      (sym (Literal.move (J.inl true))) (Literal.move (J.inl false))
      (U.arc q) (sym (cong (J.join→ not P.mirror) (U.arc q)))
    back-to-native c = Edges.change (sym north-prefix) (sym south-prefix) refl refl
      (Edges.change refl refl (sym outgoing) (sym incoming) c)

    complete-readback : back-to-native (read (P.columns q) true false) ≡ Literal.raw q
    complete-readback = cong (Edges.change (sym north-prefix) (sym south-prefix) refl refl)
        (fromPathP (λ t → column-cube (~ t)))
      ∙ fromPathP (λ t → prefix-cube (~ t))

    normalize : ColumnSquare → R.Oriented
      (U.arc (J.inl true)) (U.arc (J.inl false)) (U.arc q) (U.arc (P.mirror q))
    normalize c = Edges.change Literal.at-north (Literal.moved-pole false) refl
      (cong sym (U.arc-flip P.mirror q)) (back-to-native c)

    normalized-column : O.Column (P.shape q) → R.Oriented
      (U.arc (J.inl true)) (U.arc (J.inl false)) (U.arc q) (U.arc (P.mirror q))
    normalized-column c = normalize (read c true false)

    raw : R.Oriented
      (U.arc (J.inl true)) (U.arc (J.inl false)) (U.arc q) (U.arc (P.mirror q))
    raw = normalized-column (P.columns q)

    literal-native : Literal.native q ≡ raw
    literal-native = sym (cong
      (Edges.change Literal.at-north (Literal.moved-pole false) refl
        (cong sym (U.arc-flip P.mirror q))) complete-readback)

  open At using (raw; literal-native; normalized-column) public

actual-native : (q : J.join Bool Bool)
  → U.Transverse.native Bool q ≡ Construction.raw Signed.literal-input Bool q
actual-native q = Signed.actual-native q
  ∙ Construction.literal-native Signed.literal-input Bool q
