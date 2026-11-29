{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.VertexLinks where

-- The actual link at a marked vertex is the graph of incident vertices
-- and edges between them.  A verified closed-star decomposition compares
-- this graph with the intrinsic direction at that vertex.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not; if_then_else_; isSetBool; false≢true; true≢false)
  renaming (_≟_ to discreteBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Unit using (isPropUnit*)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no; ¬_)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.HITs.S1 using (S¹)
import Cubical.HITs.Join as Join
import Cubical.HITs.Susp as Susp
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.FlagSubcomplex as Sub
open import SyntheticGeometry.BS3.Polar.CircleTruncation using (CircleModel; equator-at-poles)

endpoint : (F : P.Presentation ℓ-zero) → P.Presentation.Edge F → Bool → P.Presentation.Vertex F
endpoint F e true = P.Presentation.source F e
endpoint F e false = P.Presentation.target F e

ends : (F : P.Presentation ℓ-zero) → P.Presentation.Edge F × Bool
  → P.Presentation.Vertex F × P.Presentation.Vertex F
ends F (e , b) = endpoint F e b , endpoint F e (not b)

incident : (F : P.Presentation ℓ-zero) → P.Presentation.Vertex F → P.Presentation.Vertex F → Type₀
incident F v w = fiber (ends F) (v , w)

simple : P.Presentation ℓ-zero → Type₀
simple F = (v w : P.Presentation.Vertex F) → isProp (incident F v w)
loopless : P.Presentation ℓ-zero → Type₀
loopless F = (v : P.Presentation.Vertex F) → incident F v v → Empty.⊥

coding : (F : P.Presentation ℓ-zero) → P.Presentation.Vertex F
  → (P.Presentation.Vertex F → C.cap_label Bool) → Type₀
coding F v label =
  ((w : P.Presentation.Vertex F) → (label w ≡ inl true → w ≡ v) × (w ≡ v → label w ≡ inl true))
  × ((w : P.Presentation.Vertex F) → (label w ≡ inr tt → incident F v w)
    × (incident F v w → label w ≡ inr tt))

south : {F : P.Presentation ℓ-zero} {v : P.Presentation.Vertex F}
  {label : P.Presentation.Vertex F → C.cap_label Bool} → coding F v label
  → (w : P.Presentation.Vertex F) → ¬ (w ≡ v) → ¬ incident F v w → label w ≡ inl false
south {label = label} code w different apart = decide (label w) refl
  where
  decide : (c : C.cap_label Bool) → label w ≡ c → label w ≡ inl false
  decide (inl true) p = Empty.rec (different (code .fst w .fst p))
  decide (inl false) p = p
  decide (inr tt) p = Empty.rec (apart (code .snd w .fst p))

label-unique : (F : P.Presentation ℓ-zero) (v : P.Presentation.Vertex F)
  (f g : P.Presentation.Vertex F → C.cap_label Bool)
  → coding F v f → coding F v g → f ≡ g
label-unique F v f g code-f code-g = funExt λ w → decide w (f w) refl
  where
  decide : (w : P.Presentation.Vertex F) (c : C.cap_label Bool) → f w ≡ c → f w ≡ g w
  decide w (inl true) p = p ∙ sym (code-g .fst w .snd (code-f .fst w .fst p))
  decide w (inr tt) p = p ∙ sym (code-g .snd w .snd (code-f .snd w .fst p))
  decide w (inl false) p = p ∙ sym (south code-g w
    (λ q → false≢true (C.same-side false true (sym p ∙ code-f .fst w .snd q)))
    (λ q → Sum.⊎Path.inl≢inr false tt (sym p ∙ code-f .snd w .snd q)))

edge-fit : (F : P.Presentation ℓ-zero) → (P.Presentation.Vertex F → C.cap_label Bool) → Type₀
edge-fit F label = (e : P.Presentation.Edge F)
  → C.compatible (label (P.Presentation.source F e)) (label (P.Presentation.target F e))

face-fit : (F : P.Presentation ℓ-zero) → (P.Presentation.Vertex F → C.cap_label Bool) → Type₀
face-fit F label = (t : P.Presentation.Triangle F)
  → C.meets_cap (label (P.Presentation.source F (P.Presentation.first F t)))
    (label (P.Presentation.target F (P.Presentation.first F t)))
    (label (P.Presentation.target F (P.Presentation.last F t)))

-- In the closed star, an edge out of the centre ends on the equator.
-- A face meets a cap as soon as its vertices cannot all neighbour the centre.
private
  compatible-neighbours : (a b : C.cap_label Bool)
    → (a ≡ inl true → b ≡ inr tt) → (b ≡ inl true → a ≡ inr tt)
    → C.compatible a b
  compatible-neighbours (inl false) (inl false) f g = refl
  compatible-neighbours (inl true) (inl true) f g = refl
  compatible-neighbours (inl true) (inl false) f g = Empty.rec (Sum.⊎Path.inl≢inr false tt (f refl))
  compatible-neighbours (inl false) (inl true) f g = Empty.rec (Sum.⊎Path.inl≢inr false tt (g refl))
  compatible-neighbours (inl _) (inr tt) f g = lift tt
  compatible-neighbours (inr tt) b f g = lift tt

  meets-if-not-all : (a b c : C.cap_label Bool)
    → (a ≡ inr tt → b ≡ inr tt → c ≡ inr tt → Empty.⊥) → C.meets_cap a b c
  meets-if-not-all (inl _) b c h = lift tt
  meets-if-not-all (inr tt) (inl _) c h = lift tt
  meets-if-not-all (inr tt) (inr tt) (inl _) h = lift tt
  meets-if-not-all (inr tt) (inr tt) (inr tt) h = Empty.rec (h refl refl refl)

no-common-neighbour : (F : P.Presentation ℓ-zero) → Type₀
no-common-neighbour F = (v : P.Presentation.Vertex F) (t : P.Presentation.Triangle F)
  → incident F v (P.Presentation.source F (P.Presentation.first F t))
  → incident F v (P.Presentation.target F (P.Presentation.first F t))
  → incident F v (P.Presentation.target F (P.Presentation.last F t)) → Empty.⊥

module _ (F : P.Presentation ℓ-zero) (v : P.Presentation.Vertex F)
  (label : P.Presentation.Vertex F → C.cap_label Bool) (code : coding F v label) where
  private
    adjacent : (x y : P.Presentation.Vertex F) → incident F x y
      → label x ≡ inl true → label y ≡ inr tt
    adjacent x y h p = code .snd y .snd (subst (λ u → incident F u y) (code .fst x .fst p) h)

  coded-edges-fit : edge-fit F label
  coded-edges-fit e = compatible-neighbours _ _
    (adjacent _ _ ((e , true) , refl)) (adjacent _ _ ((e , false) , refl))

  coded-faces-fit : no-common-neighbour F → face-fit F label
  coded-faces-fit omitted t = meets-if-not-all _ _ _ λ p q r →
    omitted v t (code .snd _ .fst p) (code .snd _ .fst q) (code .snd _ .fst r)

module Colored (F : P.Presentation ℓ-zero) (set-vertices : isSet (P.Presentation.Vertex F))
  (label : P.Presentation.Vertex F → C.cap_label Bool) (edge-ok : edge-fit F label)
  (face-ok : face-fit F label) where
  module Sorted = C.Sorted isSetBool F set-vertices label edge-ok face-ok
  module Closed = Sorted.Closed discreteBool
  open Sorted public using (Equator)

star-data : (F : P.Presentation ℓ-zero) → isSet (P.Presentation.Vertex F)
  → (P.Presentation.Vertex F → C.cap_label Bool) → Type₀
star-data F set-V label = Σ[ edge-ok ∈ edge-fit F label ] Σ[ face-ok ∈ face-fit F label ]
  (((s : Bool) → isContr (Sub.Subcomplex.Realization F (C.keep discreteBool label s)))
    × CircleModel (Colored.Equator F set-V label edge-ok face-ok))

star-at : (F : P.Presentation ℓ-zero) → isSet (P.Presentation.Vertex F) → P.Presentation.Vertex F → Type₀
star-at F set-V v = (label : P.Presentation.Vertex F → C.cap_label Bool)
  → coding F v label → star-data F set-V label

compatible-prop : (x y : C.cap_label Bool) → isProp (C.compatible x y)
compatible-prop (inl x) (inl y) = isSetBool x y
compatible-prop (inl x) (inr tt) = isPropUnit*
compatible-prop (inr tt) y = isPropUnit*

meets-prop : (x y z : C.cap_label Bool) → isProp (C.meets_cap x y z)
meets-prop (inl x) y z = isPropUnit*
meets-prop (inr tt) (inl y) z = isPropUnit*
meets-prop (inr tt) (inr tt) (inl z) = isPropUnit*
meets-prop (inr tt) (inr tt) (inr tt) = Empty.isProp⊥*

star-data-prop : (F : P.Presentation ℓ-zero) (set-V : isSet (P.Presentation.Vertex F))
  (label : P.Presentation.Vertex F → C.cap_label Bool) → isProp (star-data F set-V label)
star-data-prop F set-V label = isPropΣ (isPropΠ (λ _ → compatible-prop _ _))
  (λ _ → isPropΣ (isPropΠ (λ _ → meets-prop _ _ _))
    (λ _ → isProp× (isPropΠ (λ _ → isPropIsContr)) PT.squash₁))

star-at-prop : (F : P.Presentation ℓ-zero) (set-V : isSet (P.Presentation.Vertex F))
  (v : P.Presentation.Vertex F) → isProp (star-at F set-V v)
star-at-prop F set-V v = isPropΠ2 (λ label _ → star-data-prop F set-V label)

Star : (F : P.Presentation ℓ-zero) → P.Presentation.Vertex F → Type₀
Star F v = Σ[ h ∈ isSet (P.Presentation.Vertex F) ] star-at F h v

Star-prop : (F : P.Presentation ℓ-zero) (v : P.Presentation.Vertex F) → isProp (Star F v)
Star-prop F v = isPropΣ isPropIsSet (λ h → star-at-prop F h v)

star-certificate : {F : P.Presentation ℓ-zero} {v : P.Presentation.Vertex F}
  → (h : isSet (P.Presentation.Vertex F)) → Star F v → star-at F h v
star-certificate {F} {v} h (k , certificate) = subst (λ h → star-at F h v)
  (isPropIsSet k h) certificate

star-witness : (F : P.Presentation ℓ-zero) (set-V : isSet (P.Presentation.Vertex F))
  (v : P.Presentation.Vertex F) (label : P.Presentation.Vertex F → C.cap_label Bool)
  → coding F v label → star-data F set-V label → star-at F set-V v
star-witness F set-V v label code witness f c = subst (star-data F set-V)
  (label-unique F v label f code c) witness

module Classify (F : P.Presentation ℓ-zero) (v : P.Presentation.Vertex F)
  (discrete : Discrete (P.Presentation.Vertex F))
  (incident-decision : (w : P.Presentation.Vertex F) → Dec (incident F v w))
  (no-loops : loopless F) where

  label : P.Presentation.Vertex F → C.cap_label Bool
  label w with discrete w v
  ... | yes p = inl true
  ... | no p with incident-decision w
  ... | yes q = inr tt
  ... | no q = inl false

  north-code : (w : P.Presentation.Vertex F)
    → (label w ≡ inl true → w ≡ v) × (w ≡ v → label w ≡ inl true)
  north-code w with discrete w v
  ... | yes p = (λ _ → p) , (λ _ → refl)
  ... | no p with incident-decision w
  ... | yes q = (λ h → Empty.rec (Sum.⊎Path.inl≢inr true tt (sym h))) , (λ h → Empty.rec (p h))
  ... | no q = (λ h → Empty.rec (false≢true (C.same-side false true h))) , (λ h → Empty.rec (p h))

  zero-code : (w : P.Presentation.Vertex F)
    → (label w ≡ inr tt → incident F v w) × (incident F v w → label w ≡ inr tt)
  zero-code w with discrete w v
  ... | yes p = (λ h → Empty.rec (Sum.⊎Path.inl≢inr true tt h)) ,
    (λ h → Empty.rec (no-loops v (subst (incident F v) p h)))
  ... | no p with incident-decision w
  ... | yes q = (λ _ → q) , (λ _ → refl)
  ... | no q = (λ h → Empty.rec (Sum.⊎Path.inl≢inr false tt h)) , (λ h → Empty.rec (q h))

  code : coding F v label
  code = north-code , zero-code

abstract
  direction-from-suspension : {V E : Type₀} (e : V ≃ Susp.Susp E)
    (x y : V) → e .fst x ≡ Susp.north → e .fst y ≡ Susp.south
    → CircleModel E → E ≃ Path (∥ V ∥ 4) ∣ x ∣ₕ ∣ y ∣ₕ
  direction-from-suspension {V} {E} e x y north-beta south-beta circle =
    compEquiv (equator-at-poles E circle)
      (compEquiv (compPathlEquiv (cong ∣_∣ₕ north-beta))
        (compEquiv (compPathrEquiv (sym (cong ∣_∣ₕ south-beta)))
          (invEquiv (congEquiv {x = ∣ x ∣ₕ} {y = ∣ y ∣ₕ}
            (isoToEquiv (Trunc.mapCompIso {n = 4} (equivToIso e)))))))

module Direction (F : P.Presentation ℓ-zero) (set-V : isSet (P.Presentation.Vertex F))
  (v : P.Presentation.Vertex F) (label : P.Presentation.Vertex F → C.cap_label Bool)
  (code : coding F v label) (certificate : star-data F set-V label) where
  module Colors = Colored F set-V label (certificate .fst) (certificate .snd .fst)
  Link = Colors.Equator

  join-susp : Join.join Bool Link ≃ Susp.Susp Link
  join-susp = compEquiv (isoToEquiv Join.join-comm) (invEquiv Susp.Susp≃joinBool)

  suspension-chart : P.Realization F ≃ Susp.Susp Link
  suspension-chart = compEquiv (Colors.Closed.full-cap-chart (certificate .snd .snd .fst))
    join-susp

  north-beta : suspension-chart .fst (P.realization-vertex v) ≡ Susp.north
  north-beta = cong (join-susp .fst)
    (Colors.Closed.full-cap-chart-pole (certificate .snd .snd .fst) true v (code .fst v .snd refl))

  south-beta : (w : P.Presentation.Vertex F) → ¬ (w ≡ v) → ¬ incident F v w
    → suspension-chart .fst (P.realization-vertex w) ≡ Susp.south
  south-beta w different apart = cong (join-susp .fst)
    (Colors.Closed.full-cap-chart-pole (certificate .snd .snd .fst) false w (south code w different apart))

  direction : (w : P.Presentation.Vertex F) → ¬ (w ≡ v) → ¬ incident F v w
    → Link ≃ Path (∥ P.Realization F ∥ 4) ∣ P.realization-vertex v ∣ₕ ∣ P.realization-vertex w ∣ₕ
  direction w different apart = direction-from-suspension suspension-chart
    (P.realization-vertex v) (P.realization-vertex w) north-beta
    (south-beta w different apart) (certificate .snd .snd .snd)
