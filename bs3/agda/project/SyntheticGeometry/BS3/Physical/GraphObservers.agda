{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.GraphObservers where

-- The complete readback data of a graph map is contractible.  Edge
-- squares are retained as data, so algorithms depending on those
-- squares can be transported without truncating their target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using
  (compPath→Square; Square→compPath; compPath→Square-faces)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G

private
  variable ℓ ℓY : Level

module SquareConversion {Y : Type ℓY} {a b c d : Y}
  (p : a ≡ c) (q : b ≡ d) (r : a ≡ b) (s : c ≡ d) where
  square-section : (u : Square r s p q)
    → compPath→Square (Square→compPath u) ≡ u
  square-section u k i j = hcomp-equivFiller
    (λ k → compPath→Square-faces p q r s i j (~ k)) (inS (u i j)) (~ k)

  square-retraction : (u : p ∙ s ≡ r ∙ q)
    → Square→compPath (compPath→Square u) ≡ u
  square-retraction u k i j = hcomp-equivFiller
    (compPath→Square-faces p q r s j i) (inS (u i j)) (~ k)

  square-equiv : (p ∙ s ≡ r ∙ q) ≃ Square r s p q
  square-equiv = isoToEquiv (iso compPath→Square Square→compPath square-section square-retraction)

module Maps {V E : Type ℓ} {Y : Type ℓY} (l r : E → V)
  (points : V → Y) (paths : (e : E) → points (l e) ≡ points (r e)) where
  Graph = G.Graph V E l r
  drawing : Graph → Y
  drawing (G.vertex v) = points v
  drawing (G.edge e i) = paths e i

  record SquareObserver : Type (ℓ-max ℓ ℓY) where
    field
      map : Graph → Y
      node : (v : V) → map (G.vertex v) ≡ points v
      edge : (e : E) → Square (node (l e)) (node (r e)) (cong map (G.edge e)) (paths e)
  open SquareObserver

  read : (o : SquareObserver) (x : Graph) → map o x ≡ drawing x
  read o (G.vertex v) = node o v
  read o (G.edge e i) j = edge o e i j

  canonical-square : SquareObserver
  map canonical-square = drawing
  node canonical-square v = refl
  edge canonical-square e i j = paths e i

  square-observers-contractible : isContr SquareObserver
  square-observers-contractible .fst = canonical-square
  map (square-observers-contractible .snd o k) x = read o x (~ k)
  node (square-observers-contractible .snd o k) v j = read o (G.vertex v) (~ k ∨ j)
  edge (square-observers-contractible .snd o k) e i j = read o (G.edge e i) (~ k ∨ j)

  record Observer : Type (ℓ-max ℓ ℓY) where
    field
      map : Graph → Y
      node : (v : V) → map (G.vertex v) ≡ points v
      edge : (e : E) → cong map (G.edge e) ∙ node (r e) ≡ node (l e) ∙ paths e
  open Observer public

  to-square : Observer → SquareObserver
  SquareObserver.map (to-square o) = Observer.map o
  SquareObserver.node (to-square o) = Observer.node o
  SquareObserver.edge (to-square o) e = compPath→Square (Observer.edge o e)
  from-square : SquareObserver → Observer
  Observer.map (from-square o) = SquareObserver.map o
  Observer.node (from-square o) = SquareObserver.node o
  Observer.edge (from-square o) e = Square→compPath (SquareObserver.edge o e)

  private
    observation-section : (o : SquareObserver) → to-square (from-square o) ≡ o
    SquareObserver.map (observation-section o k) = SquareObserver.map o
    SquareObserver.node (observation-section o k) = SquareObserver.node o
    SquareObserver.edge (observation-section o k) e = SquareConversion.square-section _ _ _ _ (SquareObserver.edge o e) k
    observation-retraction : (o : Observer) → from-square (to-square o) ≡ o
    Observer.map (observation-retraction o k) = Observer.map o
    Observer.node (observation-retraction o k) = Observer.node o
    Observer.edge (observation-retraction o k) e = SquareConversion.square-retraction _ _ _ _ (Observer.edge o e) k

  observation-equiv : Observer ≃ SquareObserver
  observation-equiv = isoToEquiv (iso to-square from-square observation-section observation-retraction)

  observers-contractible : isContr Observer
  observers-contractible = isOfHLevelRespectEquiv 0 (invEquiv observation-equiv) square-observers-contractible

  compare : (a b : Observer) → a ≡ b
  compare a b = sym (observers-contractible .snd a) ∙ observers-contractible .snd b
