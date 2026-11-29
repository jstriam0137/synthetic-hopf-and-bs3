{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.EquatorialMeridianData where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Physical.MixedMeridians as M
import SyntheticGeometry.BS3.Physical.MeridianConeRules as R
import SyntheticGeometry.BS3.Physical.ConeBoundaryRestriction as B

private
  variable ℓ : Level

module Forward {N Q : Type ℓ} (n : N) (u : Q) where
  Param = singl u
  target : Param → Jn.join N Q
  target z = Jn.inr (z .fst)
  first : (z : Param) → Jn.inl n ≡ target z
  first z = Jn.push n (z .fst)
  last : (z : Param) → Jn.inr u ≡ target z
  last z = cong Jn.inr (z .snd)
  square : (z : Param) → Square (first z) (last z) (Jn.push n u) refl
  square z = compPath→Square (M.triangle n (z .snd) ∙ rUnit (first z))
  walk : (z : Param) → Jn.push n u ∙ last z ≡ first z
  walk z = M.triangle n (z .snd)
  module Cal = R.Calibration (isContrSingl u) (u , refl) (Jn.push n u)
    target first last square walk
  open Cal public using (edge; coherence)

module Backward {N Q : Type ℓ} (n : N) (u : Q) where
  module F = Forward n u
  walk : (z : F.Param) → sym (Jn.push n u) ∙ F.first z ≡ F.last z
  walk z = O.Coordinates.walk (z .fst) (inr u) (inl n) tt* (z .snd) tt* tt*
  module Cal = R.Calibration (isContrSingl u) (u , refl) (sym (Jn.push n u))
    F.target F.last F.first (λ z i j → F.square z (~ i) j) walk
  open Cal public using (edge; coherence)

module Mapped {Q Y : Type ℓ} (f : Q → Y) {x y : Q} (p : x ≡ y) where
  module T = R.Calibrated p
  target : T.Triangles → Y
  target z = f (T.apex z)
  first : (z : T.Triangles) → f x ≡ target z
  first z = cong f (T.first z)
  last : (z : T.Triangles) → f y ≡ target z
  last z = cong f (T.last z)
  square : (z : T.Triangles) → Square (first z) (last z) (cong f p) refl
  square z i j = f (T.square z i j)
  walk : (z : T.Triangles) → cong f p ∙ last z ≡ first z
  walk z = sym (cong-∙ f p (T.last z)) ∙ cong (cong f) (R.norm (T.square z))
  module Cal = R.Calibration T.triangles-contractible T.initial (cong f p)
    target first last square walk
  open Cal public using (edge; coherence)

module Rim {N U Q : Type ℓ} (view : U → Q) where
  F : Jn.join N U → Jn.join N Q
  F = Jn.join→ (λ n → n) view
  tag : N ⊎ U → N ⊎ Q
  tag (inl n) = inl n
  tag (inr u) = inr (view u)
  vertex : (x : N ⊎ U) → F (O.Coordinates.ray x) ≡ O.Coordinates.ray (tag x)
  vertex (inl n) = refl
  vertex (inr u) = refl
  line : (x y : N ⊎ U) → O.Coordinates.Wire x y → O.Coordinates.Wire (tag x) (tag y)
  line (inl n) (inl m) e = e
  line (inl n) (inr u) e = e
  line (inr u) (inl n) e = e
  line (inr u) (inr v) e = cong view e
  edge : (x y : N ⊎ U) (e : O.Coordinates.Wire x y)
    → cong F (O.Coordinates.segment x y e) ∙ vertex y
      ≡ vertex x ∙ O.Coordinates.segment (tag x) (tag y) (line x y e)
  edge (inl n) (inl m) e = R.Calibrated.label (cong Jn.inl e)
  edge (inl n) (inr u) e = Forward.edge n (view u)
  edge (inr u) (inl n) e = Backward.edge n (view u)
  edge (inr u) (inr v) e = Mapped.edge Jn.inr (cong view e)

  module Center (q : Q) (m : (u : U) → view u ≡ q) where
    weights : (x : N ⊎ U) → O.Coordinates.Chart q (tag x)
    weights (inl n) = tt*
    weights (inr u) = m u
    laws : (x y : N ⊎ U) (e : O.Coordinates.Wire x y)
      → O.Coordinates.Permits q (tag x) (tag y) (line x y e) (weights x) (weights y)
    laws (inl n) y e = tt*
    laws (inr u) (inl n) e = tt*
    laws (inr u) (inr v) e = R.norm (λ i j → m (e i) j)
    meridian = M.path {N = N} view q m
    vertices : (x : N ⊎ U)
      → meridian (O.Coordinates.ray x)
        ≡ vertex x ∙ O.Coordinates.radius q (tag x) (weights x)
    vertices (inl n) = lUnit (Jn.push n q)
    vertices (inr u) = lUnit (cong Jn.inr (m u))
    edge-rule : (x y : N ⊎ U) (e : O.Coordinates.Wire x y)
      → PathP (λ k → Square (vertices x k) (vertices y k)
          (cong F (O.Coordinates.segment x y e)) refl)
        (λ i j → meridian (O.Coordinates.segment x y e i) j)
        (B.edge-path (cong F (O.Coordinates.segment x y e)) (vertex x) (vertex y)
          (O.Coordinates.segment (tag x) (tag y) (line x y e))
          (O.Coordinates.radius q (tag x) (weights x))
          (O.Coordinates.radius q (tag y) (weights y))
          (edge x y e)
          (O.Coordinates.walk q (tag x) (tag y) (line x y e) (weights x) (weights y) (laws x y e)))
    edge-rule (inl n) (inl v) e = R.unit-square (λ i j → Jn.push (e i) q j)
    edge-rule (inl n) (inr u) e = Forward.coherence n (view u) (q , m u)
    edge-rule (inr u) (inl n) e = Backward.coherence n (view u) (q , m u)
    edge-rule (inr u) (inr v) e = Mapped.coherence Jn.inr (cong view e)
      ((q , m v) , m u , (λ i j → m (e (~ i)) j))

