{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveSweep where

-- The actual signed transverse sweep is assembled from the marked
-- contractible carriers.  Every restriction is an equality of complete
-- columns, and the equatorial column is shared before gluing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.CarrierColumns as Carrier
import SyntheticGeometry.BS3.Selected.TransverseConeChart as Chart
import SyntheticGeometry.BS3.Selected.JoinPanels as Panels

private variable ℓA ℓB : Level

module Motion (A : Type ℓA) (f : A → A)
  (h : (q : J.join A A) → J.join→ f f q ≡ q) (B : Type ℓB) where
  module Draw = Carrier.Draw A f h
  module Target = Chart.Chart A A B using (read)
  Sphere = J.join A (J.join A B)
  Q = J.join A B

  plane : J.join A A → Sphere
  plane = Target.read ∘ J.inl
  mirror : Q → Q
  mirror = J.join→ f (λ x → x)
  index : B → Draw.K → Q
  index k = J.join→ (λ a → a) (λ _ → k)

  shape : Q → O.Shape A Sphere
  shape q .O.Shape.x₀ a = J.inl (f a)
  shape q .O.Shape.x₁ a = J.inl a
  shape q .O.Shape.y = J.inr (mirror q)
  shape q .O.Shape.z = J.inr q
  shape q .O.Shape.left a = cong plane (h (J.inl a))
  shape q .O.Shape.incoming a = J.push (f a) (mirror q)
  shape q .O.Shape.outgoing a = J.push a q

  shared : (b : A) → O.Column (shape (J.inl b))
  shared b = O.map-column plane (Draw.circle-column b)

  module Hemisphere (k : B) where
    module Inclusion = Chart.Include {A = A} {B = A} {C = B} {D = Unit} (λ _ → k)
      using (chart; comparison; comparison-original)

    middle : Draw.K → O.Shape A Sphere
    middle q .O.Shape.x₀ a = J.inl (f a)
    middle q .O.Shape.x₁ a = J.inl a
    middle q .O.Shape.y = J.inr (index k (Draw.mirror q))
    middle q .O.Shape.z = J.inr (index k q)
    middle q .O.Shape.left a = cong plane (h (J.inl a))
    middle q .O.Shape.incoming a = J.push (f a) (index k (Draw.mirror q))
    middle q .O.Shape.outgoing a = J.push a (index k q)

    coordinates : (q : Draw.K) → O.post Inclusion.chart (Draw.shape q) ≡ middle q
    coordinates q t .O.Shape.x₀ a = J.inl (f a)
    coordinates q t .O.Shape.x₁ a = J.inl a
    coordinates q t .O.Shape.y = Inclusion.comparison (J.inr (Draw.mirror q)) t
    coordinates q t .O.Shape.z = Inclusion.comparison (J.inr q) t
    coordinates q t .O.Shape.left a = cong plane (h (J.inl a))
    coordinates q t .O.Shape.incoming a i = Inclusion.comparison (J.push (f a) (Draw.mirror q) i) t
    coordinates q t .O.Shape.outgoing a i = Inclusion.comparison (J.push a q i) t

    before : (q : Draw.K) → O.Column (middle q)
    before q = subst O.Column (coordinates q) (O.map-column Inclusion.chart (Draw.drawing q))

    mirror-index : (q : Draw.K) → index k (Draw.mirror q) ≡ mirror (index k q)
    mirror-index (J.inl a) = refl
    mirror-index (J.inr tt) = refl
    mirror-index (J.push a tt i) = refl

    last : (q : Draw.K) → middle q ≡ shape (index k q)
    last q t .O.Shape.x₀ a = J.inl (f a)
    last q t .O.Shape.x₁ a = J.inl a
    last q t .O.Shape.y = J.inr (mirror-index q t)
    last q t .O.Shape.z = J.inr (index k q)
    last q t .O.Shape.left a = cong plane (h (J.inl a))
    last q t .O.Shape.incoming a = J.push (f a) (mirror-index q t)
    last q t .O.Shape.outgoing a = J.push a (index k q)

    disk : (q : Draw.K) → O.Column (shape (index k q))
    disk q = subst O.Column (last q) (before q)

    disk-equator : (b : A) → disk (J.inl b) ≡ shared b
    disk-equator b = transportRefl (before (J.inl b))
      ∙ transportRefl (O.map-column Inclusion.chart (O.map-column Draw.core (Draw.circle-column b)))

  module Glue = Panels.Cones (λ q → O.Column (shape q)) shared
  relative : Glue.Relative
  relative = Glue.sew (λ k → Hemisphere.disk k , Hemisphere.disk-equator k)
  columns : (q : Q) → O.Column (shape q)
  columns = relative .fst

  full-restriction : (k : B) → Glue.restrict relative k
    ≡ (Hemisphere.disk k , Hemisphere.disk-equator k)
  full-restriction = Glue.restrict-sew (λ k → Hemisphere.disk k , Hemisphere.disk-equator k)

  restricts : (k : B) (q : Draw.K) → columns (index k q) ≡ Hemisphere.disk k q
  restricts k q = cong (λ d → d .fst q) (full-restriction k)

  sweep : (x : Sphere) → J.join→ f mirror x ≡ x
  sweep (J.inl a) = cong plane (h (J.inl a))
  sweep (J.inr q) = columns q .fst
  sweep (J.push a q i) j = columns q .snd a i j

  pole : (a : A) → sweep (J.inl a) ≡ cong plane (h (J.inl a))
  pole a = refl
