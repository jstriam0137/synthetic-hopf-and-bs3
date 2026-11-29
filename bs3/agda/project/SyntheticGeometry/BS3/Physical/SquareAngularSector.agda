{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SquareAngularSector where

-- The full square subdivision minus the opposite normal vertex carries
-- a specified coherent radius from the chosen normal endpoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
open import SyntheticGeometry.BS3.Physical.AngularSector

module Square (V : Type) (b : Bool) where
  module Graph = Sub.Subdivision Bool V using (Node; Dart; source; target; diagram; equivalence)
  Member : Graph.Node → Type
  Member (inl (k , x)) = Unit
  Member (inr (inl k)) = b ≡ k
  Member (inr (inr x)) = Unit

  member-is-prop : (v : Graph.Node) → isProp (Member v)
  member-is-prop (inl _) = isPropUnit
  member-is-prop (inr (inl k)) = isSetBool b k
  member-is-prop (inr (inr _)) = isPropUnit

  radial : (v : Graph.Node) → Member v → Jn.inl b ≡ Graph.equivalence .fst (G.vertex v)
  radial (inl (k , x)) m = Jn.push b x
  radial (inr (inl k)) m = cong Jn.inl m
  radial (inr (inr x)) m = Jn.push b x

  dart : (e : Graph.Dart) (a : Member (Graph.source e)) (c : Member (Graph.target e))
    → radial (Graph.source e) a ∙ cong (Graph.equivalence .fst) (G.edge e)
      ≡ radial (Graph.target e) c
  dart ((k , x) , true) a c = J
    (λ k c → Jn.push b x ∙ sym (Jn.push k x) ≡ cong Jn.inl c)
    (rCancel (Jn.push b x)) c
  dart ((k , x) , false) a c = sym (rUnit (Jn.push b x))

  sector : Sector Graph.diagram (Graph.equivalence .fst) (Jn.inl b)
  member sector = Member
  member-prop sector = member-is-prop
  radius sector = radial
  commute sector = dart

  allowed : (v : Graph.Node) → ¬ (v ≡ inr (inl (not b))) → Member v
  allowed (inl _) avoids = tt
  allowed (inr (inr _)) avoids = tt
  allowed (inr (inl k)) avoids = decide b k avoids
    where
    bad : Bool → Graph.Node
    bad k = inr (inl k)
    decide : (b k : Bool) → ¬ (bad k ≡ bad (not b)) → b ≡ k
    decide false false h = refl
    decide false true h = Empty.rec (h refl)
    decide true false h = Empty.rec (h refl)
    decide true true h = refl
