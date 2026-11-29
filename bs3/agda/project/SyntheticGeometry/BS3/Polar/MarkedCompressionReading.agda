{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.MarkedCompressionReading where

-- A signed mixed polygon's incidence compression reads the exact
-- marked-dart cocycle.  The proof keeps all graph-edge paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.HalfWalkReading as Paths
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as D
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as B
import SyntheticGeometry.BS3.Polar.MixedCompression as C
import SyntheticGeometry.BS3.Polar.FanLoopReading as F
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W

module Reading (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (axis-dec : Discrete A) (side-dec : Discrete Side)
  (corner-dec : Discrete (D.Model.Corner A Side L (λ j → k j .fst)))
  (next : A → A) (free : (j : A) → ¬ (next j ≡ j))
  (normal : D.Model.Corner A Side L (λ j → k j .fst)) where
  module Model = D.Model A Side L (λ j → k j .fst) using (Corner; Face; Dart; corner; face; Polygon)
  module Compression = C.Construction A Side L (λ j → k j .fst) axis-dec corner-dec normal
    using (compress; corner-color; side-color; incidence)
  module Incidence = B.Mixed A Side L (λ j → k j .fst) side-dec next using (bit)
  i : A
  i = normal .fst .fst
  direction : Model.Corner → Side
  direction ((m , u) , p) = k (next m) .fst (u (next m , free m))
  mark : L i → base ≡ base
  mark x = if B.equal-bit side-dec (k i .fst x) (direction normal) then loop else refl
  module Circle = F.Reading (L i) mark using (read; ray; ray-natural; module Graph)
  module Graph = Circle.Graph Model.corner Model.face Compression.corner-color
    Compression.side-color Compression.incidence using (weights; comparison)
  weight : Model.Dart → base ≡ base
  weight = Count.marked-dart Model.corner Incidence.bit normal corner-dec

  bit-at-normal : (e : Model.Dart) → Model.corner e ≡ normal
    → Incidence.bit e ≡ B.equal-bit side-dec (k i .fst (Model.face e .fst i)) (direction normal)
  bit-at-normal ((f , m) , p , q) h = cong₂ (B.equal-bit side-dec)
    (cong (λ m → k m .fst (f m)) (cong (λ c → c .fst .fst) h)) (cong direction h)

  private
    zero-weight : (b : Bool) → refl {x = base} ≡ (if b then refl else refl)
    zero-weight true = refl
    zero-weight false = refl

  weights-agree : (e : Model.Dart) → Graph.weights e ≡ weight e
  weights-agree e@((f , m) , p , q) with axis-dec m i
  ... | yes z with corner-dec (Model.corner e) normal
  ...   | yes h = cong (λ b → if b then loop else refl) (sym (bit-at-normal e h))
  ...   | no n = zero-weight (Incidence.bit e)
  weights-agree e@((f , m) , p , q) | no n with corner-dec (Model.corner e) normal
  ... | yes h = Empty.rec (n (cong (λ c → c .fst .fst) h))
  ... | no h = zero-weight (Incidence.bit e)

  comparison : (x : Model.Polygon) → W.collapse weight x ≡ Circle.read (Compression.compress x)
  comparison x = cong (λ w → W.collapse w x) (funExt (λ e → sym (weights-agree e)))
    ∙ Graph.comparison x

  corner-reading : (c : Model.Corner) (b : Bool) (h : Compression.corner-color c ≡ inl b)
    → comparison (G.vertex (inl c)) ∙ cong Circle.read (cong Fan.Coordinates.ray h) ≡ refl
  corner-reading c b h = sym (assoc refl (Circle.ray (Compression.corner-color c))
      (cong Circle.read (cong Fan.Coordinates.ray h)))
    ∙ cong (refl ∙_) (Circle.ray-natural h) ∙ sym (lUnit refl)

  normalized-reading : {c e : Model.Corner} (p : Path Model.Polygon (G.vertex (inl c)) (G.vertex (inl e)))
    (n : Compression.corner-color c ≡ inl true) (s : Compression.corner-color e ≡ inl false)
    → cong Circle.read ((sym (cong Fan.Coordinates.ray n) ∙ cong Compression.compress p)
        ∙ cong Fan.Coordinates.ray s) ≡ cong (W.collapse weight) p
  normalized-reading {c} {e} p n s = Paths.normalized-reading (W.collapse weight)
    Compression.compress Circle.read comparison p (cong Fan.Coordinates.ray n)
    (cong Fan.Coordinates.ray s) refl refl (corner-reading c true n) (corner-reading e false s)
    ∙ cong (_∙ refl) (sym (lUnit (cong (W.collapse weight) p)))
    ∙ sym (rUnit (cong (W.collapse weight) p))

  marked-loop : (r : L i) → k i .fst r ≡ direction normal → mark r ≡ loop
  marked-loop r h with side-dec (k i .fst r) (direction normal)
  ... | yes _ = refl
  ... | no n = Empty.rec (n h)
  model-path : L i → Path (J.join Bool (L i)) (J.inl true) (J.inl false)
  model-path r = J.push true r ∙ sym (J.push false r)
  model-reading : (r : L i) → k i .fst r ≡ direction normal
    → cong Circle.read (model-path r) ≡ loop
  model-reading r h = cong-∙ Circle.read (J.push true r) (sym (J.push false r))
    ∙ cong (_∙ refl) (marked-loop r h) ∙ sym (rUnit loop)
