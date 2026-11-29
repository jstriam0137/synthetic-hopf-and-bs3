{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SpokeWires where

-- The angular incidence proof gives the exact outer-cone wire.  This
-- comparison retains the full graph homotopy and its vertex equation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.SpokeEdgeReduction as S
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Physical.EquatorialMeridianCone as E

wire : {V : Type} (x y : Bool ⊎ V) → S.Adjacent x y → O.Coordinates.Wire x y
wire (inl n) (inl m) p = p
wire (inr a) (inr b) p = p
wire (inl n) (inr b) p = tt*
wire (inr a) (inl m) p = tt*

ray : {V : Type} (x : Bool ⊎ V) → Fan.Coordinates.ray x ≡ O.Coordinates.ray x
ray (inl n) = refl
ray (inr a) = refl
segment : {V : Type} (x y : Bool ⊎ V) (p : S.Adjacent x y)
  → S.arc x y p ∙ ray y ≡ ray x ∙ O.Coordinates.segment x y (wire x y p)
segment (inl n) (inl m) p = sym (rUnit _) ∙ lUnit _
segment (inr a) (inr b) p = sym (rUnit _) ∙ lUnit _
segment (inl n) (inr b) p = sym (rUnit _) ∙ lUnit _
segment (inr a) (inl m) p = sym (rUnit _) ∙ lUnit _

module Graph {V : Type} (D : R.Diagram ℓ-zero) (setV : isSet V)
  (read : R.Realization D → Jn.join Bool V) (code : C.Code D read)
  (adj : (e : R.Edges D) → S.Adjacent (code (R.source D e) .fst) (code (R.target D e) .fst)) where
  module Angular = S.Graph D setV read code adj using (drawing)
  wires : (e : R.Edges D) → O.Coordinates.Wire (code (R.source D e) .fst) (code (R.target D e) .fst)
  wires e = wire _ _ (adj e)
  module View {Q : Type} (view : V → Q) where
    module Cone = E.Rim.Graph view (R.source D) (R.target D) (λ v → code v .fst) wires using (draw)
    drawing-path : (x : R.Realization D) → Angular.drawing x ≡ Cone.draw x
    drawing-path (G.vertex v) = ray (code v .fst)
    drawing-path (G.edge e i) j = compPath→Square (segment _ _ (adj e)) i j
    module Normalize (normalizes : (x : R.Realization D) → read x ≡ Angular.drawing x)
      (at-node : (v : R.Vertices D) → normalizes (G.vertex v) ≡ code v .snd) where
      agrees : (x : R.Realization D) → read x ≡ Cone.draw x
      agrees x = normalizes x ∙ drawing-path x
      vertex : (v : R.Vertices D) → agrees (G.vertex v) ≡ code v .snd ∙ ray (code v .fst)
      vertex v = cong (_∙ ray (code v .fst)) (at-node v)
