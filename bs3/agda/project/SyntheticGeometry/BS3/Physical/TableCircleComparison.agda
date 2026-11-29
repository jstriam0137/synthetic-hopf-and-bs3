{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.TableCircleComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as EdgeTables
import SyntheticGeometry.BS3.Physical.TrianglePerimeter as T
import SyntheticGeometry.BS3.Physical.CirclePasting as P
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

private
  labeled-route : {ℓ ℓ' : Level} {V : Type ℓ} {Y : Type ℓ'}
    (point : V → Y) {a b x y : V} {s t : Y}
    (na : s ≡ point a) (nb : t ≡ point b) (h : s ≡ t) (k : a ≡ b)
    (u : a ≡ x) (v : b ≡ y)
    → h ∙ nb ≡ na ∙ cong point k
    → P.route (na ∙ cong point u) h (nb ∙ cong point v)
      ≡ cong point (sym u ∙ k ∙ v)
  labeled-route point na nb h k u v square =
    cong (_∙ (h ∙ (nb ∙ cong point v))) (symDistr na (cong point u))
    ∙ sym (assoc (sym (cong point u)) (sym na) (h ∙ (nb ∙ cong point v)))
    ∙ cong (sym (cong point u) ∙_)
      (cong (sym na ∙_)
        (assoc h nb (cong point v) ∙ cong (_∙ cong point v) square
          ∙ sym (assoc na (cong point k) (cong point v)))
        ∙ P.cancel na (cong point k ∙ cong point v))
    ∙ sym (cong-∙ point (sym u) (k ∙ v)
      ∙ cong (sym (cong point u) ∙_) (cong-∙ point k v))

module Tables {ℓ : Level} (D : R.Diagram ℓ) where
  module B = EdgeTables.Tables (T.diagram {ℓ}) D
    using (Full; observer; module View; module Colored)

  root : (a b : B.Full) (h : a ≡ b) (v : T.Corner {ℓ})
    → cong (λ z → B.observer z (G.vertex v)) h ∙ B.View.node (b .snd) v
      ≡ B.View.node (a .snd) v
        ∙ cong G.vertex (cong (λ z → F.vertices (z .fst) v) h)
  root a b h v = Square→compPath (λ i j → B.View.node (h i .snd) v j)

  at-start : (setV : isSet (R.Vertices D)) (a b : B.Full) (h : a ≡ b)
    {x y : R.Vertices D}
    (u : F.vertices (a .fst) T.low ≡ x) (v : F.vertices (b .fst) T.low ≡ y)
    (p : B.observer a (T.tour Circle.base) ≡ G.vertex x)
    (q : B.observer b (T.tour Circle.base) ≡ G.vertex y)
    → p ≡ B.View.node (a .snd) T.low ∙ cong G.vertex u
    → q ≡ B.View.node (b .snd) T.low ∙ cong G.vertex v
    → (expected : x ≡ y)
    → P.route p (cong (λ z → B.observer z (T.tour Circle.base)) h) q
      ≡ cong G.vertex expected
  at-start setV a b h u v p q p-read q-read expected =
    cong₂ (λ p q → P.route p (cong (λ z → B.observer z (T.tour Circle.base)) h) q) p-read q-read
    ∙ labeled-route G.vertex (B.View.node (a .snd) T.low) (B.View.node (b .snd) T.low)
      (cong (λ z → B.observer z (T.tour Circle.base)) h)
      (cong (λ z → F.vertices (z .fst) T.low) h) u v (root a b h T.low)
    ∙ cong (cong G.vertex) (setV _ _ _ expected)

  module Colored {N A Z : Type ℓ} (setA : isSet A) (setZ : isSet Z)
    (color : R.Vertices D → Labels N A Z)
    (adj : (e : R.Edges D) → Adjacent (color (R.source D e)) (color (R.target D e))) where
    module C = B.Colored setA setZ color adj using (graph; radius; Allowed; center; transports)

    centered : (a b : B.Full) (h : a ≡ b) (p q : A ⊎ Z) (s : q ≡ p)
      (left : (v : T.Corner {ℓ}) → C.Allowed p (color (F.vertices (a .fst) v)))
      (right : (v : T.Corner {ℓ}) → C.Allowed q (color (F.vertices (b .fst) v)))
      (x : T.Perimeter {ℓ})
      → cong C.graph (cong (λ z → B.observer z x) h)
        ∙ (C.radius b q right x ∙ cong C.center s) ≡ C.radius a p left x
    centered a b h p q s left right x =
      assoc (cong C.graph (cong (λ z → B.observer z x) h)) (C.radius b q right x) (cong C.center s)
      ∙ cong (_∙ cong C.center s) (C.transports a b h p q (sym s) left right x)
      ∙ sym (assoc (C.radius a p left x) (sym (cong C.center s)) (cong C.center s))
      ∙ cong (C.radius a p left x ∙_) (lCancel (cong C.center s))
      ∙ sym (rUnit (C.radius a p left x))

    module Curves (a b : B.Full) (h : a ≡ b) (p q : A ⊎ Z) (s : q ≡ p)
      (left : (v : T.Corner {ℓ}) → C.Allowed p (color (F.vertices (a .fst) v)))
      (right : (v : T.Corner {ℓ}) → C.Allowed q (color (F.vertices (b .fst) v)))
      (raw physical : Circle.S¹ → R.Realization D)
      (raw-path : (z : Circle.S¹) → B.observer a (T.tour z) ≡ raw z)
      (physical-path : (z : Circle.S¹) → B.observer b (T.tour z) ≡ physical z)
      (raw-radius : (z : Circle.S¹) → C.graph (raw z) ≡ C.center p)
      (physical-radius : (z : Circle.S¹) → C.graph (physical z) ≡ C.center q)
      (raw-read : (z : Circle.S¹) → cong C.graph (raw-path z) ∙ raw-radius z ≡ C.radius a p left (T.tour z))
      (physical-read : (z : Circle.S¹) → cong C.graph (physical-path z) ∙ physical-radius z ≡ C.radius b q right (T.tour z)) where
      path : (z : Circle.S¹) → raw z ≡ physical z
      path z = P.route (raw-path z) (cong (λ c → B.observer c (T.tour z)) h) (physical-path z)
      reads : (z : Circle.S¹)
        → cong C.graph (path z) ∙ (physical-radius z ∙ cong C.center s) ≡ raw-radius z
      reads z = P.pastes C.graph (raw-path z) (cong (λ c → B.observer c (T.tour z)) h)
        (physical-path z) (raw-radius z) (C.radius a p left (T.tour z))
        (physical-radius z) (C.radius b q right (T.tour z)) (cong C.center s)
        (raw-read z) (physical-read z) (centered a b h p q s left right (T.tour z))
