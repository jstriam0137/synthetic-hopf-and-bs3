{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.TrisectedFan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt*)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Polar.FanData as F
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
open import SyntheticGeometry.BS3.Polar.TrisectedJoin using (Three; first; middle; last)
import SyntheticGeometry.BS3.Polar.TrisectedJoin as Tri

module Construction (V : Type₀) where
  module T = Tri.Construction Bool V
    using (Corner; Face; Dart; Graph; corner; face; forward; equivalence)
  corner : T.Dart → T.Corner
  corner = T.corner
  face : T.Dart → T.Face
  face = T.face
  corner-color : T.Corner → Bool ⊎ V
  corner-color (inl a) = inl a
  corner-color (inr (a , b)) = inr b
  side-color : T.Face → V
  side-color (inl b) = b
  side-color (inr (a , b)) = b
  incidence : (e : T.Dart) → Fan.Coordinates.incident (corner-color (corner e)) (side-color (face e))
  incidence ((a , b) , first) = tt*
  incidence ((a , b) , middle) = refl
  incidence ((a , b) , last) = refl

  data-fan : F.Data V
  F.Data.Corner data-fan = T.Corner
  F.Data.Face data-fan = T.Face
  F.Data.Dart data-fan = T.Dart
  F.Data.corner data-fan = corner
  F.Data.face data-fan = face
  F.Data.corner-color data-fan = corner-color
  F.Data.side-color data-fan = side-color
  F.Data.incidence data-fan = incidence

  compression-readback : (x : T.Graph) → F.Drawing.compress data-fan x ≡ T.forward x
  compression-readback (G.vertex (inl (inl a))) = refl
  compression-readback (G.vertex (inl (inr (a , b)))) = refl
  compression-readback (G.vertex (inr (inl b))) = refl
  compression-readback (G.vertex (inr (inr (a , b)))) = refl
  compression-readback (G.edge ((a , b) , first) i) = refl
  compression-readback (G.edge ((a , b) , middle) i) = refl
  compression-readback (G.edge ((a , b) , last) i) = refl

  compression-is-equiv : isEquiv (F.Drawing.compress data-fan)
  compression-is-equiv = subst isEquiv (sym (funExt compression-readback)) (T.equivalence .snd)
