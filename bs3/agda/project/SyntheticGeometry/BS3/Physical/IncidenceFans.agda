{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.IncidenceFans where

-- Literal normal/sign rays on an incidence graph. The chosen normal
-- hemisphere has coherent radii on every permitted edge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit; Unit*; tt*)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.AngularSector as S

module Coordinates {ℓ : Level} {V : Type ℓ} where
  ray : Bool ⊎ V → Jn.join Bool V
  ray (inl b) = Jn.inl b
  ray (inr x) = Jn.inr x
  member : Bool → Bool ⊎ V → Type
  member b (inl k) = b ≡ k
  member b (inr _) = Unit
  member-prop : (b : Bool) (v : Bool ⊎ V) → isProp (member b v)
  member-prop b (inl k) = isSetBool b k
  member-prop b (inr _) = isPropUnit
  spoke : (b : Bool) (v : Bool ⊎ V) → member b v → Jn.inl b ≡ ray v
  spoke b (inl k) p = cong Jn.inl p
  spoke b (inr x) m = Jn.push b x
  incident : Bool ⊎ V → V → Type ℓ
  incident (inl b) x = Unit*
  incident (inr y) x = y ≡ x
  draw : (v : Bool ⊎ V) (x : V) → incident v x → ray v ≡ Jn.inr x
  draw (inl b) x m = Jn.push b x
  draw (inr y) x p = cong Jn.inr p
  triangle : (b : Bool) (v : Bool ⊎ V) (x : V) (q : incident v x) (p : member b v)
    → spoke b v p ∙ draw v x q ≡ Jn.push b x
  triangle b (inl k) x q p = J (λ k p → cong Jn.inl p ∙ Jn.push k x ≡ Jn.push b x)
    (sym (lUnit (Jn.push b x))) p
  triangle b (inr y) x q p = J (λ x q → Jn.push b y ∙ cong Jn.inr q ≡ Jn.push b x)
    (sym (rUnit (Jn.push b y))) q

module Graph {ℓ : Level} {C F E V : Type ℓ} (corner : E → C) (side : E → F)
  (corner-color : C → Bool ⊎ V) (side-color : F → V)
  (incidence : (e : E) → Coordinates.incident (corner-color (corner e)) (side-color (side e))) where
  Node = C ⊎ F
  source target : E → Node
  source e = inl (corner e)
  target e = inr (side e)
  diagram : R.Diagram ℓ
  R.Vertices diagram = Node
  R.Edges diagram = E
  R.source diagram = source
  R.target diagram = target
  color : Node → Bool ⊎ V
  color (inl c) = corner-color c
  color (inr f) = inr (side-color f)
  compress : R.Realization diagram → Jn.join Bool V
  compress (G.vertex v) = Coordinates.ray (color v)
  compress (G.edge e i) = Coordinates.draw (corner-color (corner e)) (side-color (side e)) (incidence e) i

  sector : (b : Bool) → S.Sector diagram compress (Jn.inl b)
  S.member (sector b) v = Coordinates.member b (color v)
  S.member-prop (sector b) v = Coordinates.member-prop b (color v)
  S.radius (sector b) v = Coordinates.spoke b (color v)
  S.commute (sector b) e a c = Coordinates.triangle b (corner-color (corner e))
    (side-color (side e)) (incidence e) a
