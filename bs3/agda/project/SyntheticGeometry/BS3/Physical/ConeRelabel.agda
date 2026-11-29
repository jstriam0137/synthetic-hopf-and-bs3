{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.ConeRelabel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.OuterCone as O

private
  variable ℓ : Level

rewire : {N Q : Type ℓ} {x y x′ y′ : N ⊎ Q}
  → x ≡ x′ → y ≡ y′ → O.Coordinates.Wire x y → O.Coordinates.Wire x′ y′
rewire p q w = transport (λ i → O.Coordinates.Wire (p i) (q i)) w

move : {N Q : Type ℓ} (q : Q) {x y : N ⊎ Q}
  → x ≡ y → O.Coordinates.Chart q x → O.Coordinates.Chart q y
move q p w = subst (O.Coordinates.Chart q) p w

module Change {N Q V E S : Type ℓ} (one : isGroupoid Q)
  (l r : E → V) (f : G.Graph V E l r → Jn.join N Q)
  (tag : V → N ⊎ Q)
  (wire : (e : E) → O.Coordinates.Wire (tag (l e)) (tag (r e)))
  (node : (v : V) → f (G.vertex v) ≡ O.Coordinates.ray (tag v))
  (edge : (e : E) → cong f (G.edge e) ∙ node (r e)
    ≡ node (l e) ∙ O.Coordinates.segment (tag (l e)) (tag (r e)) (wire e))
  (center : S → Q)
  (weights : (s : S) (v : V) → O.Coordinates.Chart (center s) (tag v))
  (laws : (s : S) (e : E) → O.Coordinates.Permits (center s)
    (tag (l e)) (tag (r e)) (wire e) (weights s (l e)) (weights s (r e)))
  (tag′ : V → N ⊎ Q) (labels : (v : V) → tag v ≡ tag′ v)
  (wire′ : (e : E) → O.Coordinates.Wire (tag′ (l e)) (tag′ (r e)))
  (lines : (e : E) → rewire (labels (l e)) (labels (r e)) (wire e) ≡ wire′ e)
  (weights′ : (s : S) (v : V) → O.Coordinates.Chart (center s) (tag′ v))
  (values : (s : S) (v : V) → move (center s) (labels v) (weights s v) ≡ weights′ s v)
  (laws′ : (s : S) (e : E) → O.Coordinates.Permits (center s)
    (tag′ (l e)) (tag′ (r e)) (wire′ e) (weights′ s (l e)) (weights′ s (r e))) where
  open O.Coordinates {N = N} {Q = Q}

  tags : I → V → N ⊎ Q
  tags i v = labels v i
  wires : PathP (λ i → (e : E) → Wire (tags i (l e)) (tags i (r e))) wire wire′
  wires i e = toPathP {A = λ k → Wire (tags k (l e)) (tags k (r e))} (lines e) i
  weight-path : (s : S) → PathP (λ i → (v : V) → Chart (center s) (tags i v))
    (weights s) (weights′ s)
  weight-path s i v = toPathP {A = λ k → Chart (center s) (tags k v)} (values s v) i
  law-path : (s : S) → PathP (λ i → (e : E) → Permits (center s)
    (tags i (l e)) (tags i (r e)) (wires i e)
    (weight-path s i (l e)) (weight-path s i (r e))) (laws s) (laws′ s)
  law-path s = isProp→PathP (λ i → isPropΠ (λ e → permits-prop one (center s)
    (tags i (l e)) (tags i (r e)) (wires i e)
    (weight-path s i (l e)) (weight-path s i (r e)))) _ _

  Data : I → Type ℓ
  Data i = Σ[ n ∈ ((v : V) → f (G.vertex v) ≡ ray (tags i v)) ]
    ((e : E) → cong f (G.edge e) ∙ n (r e)
      ≡ n (l e) ∙ segment (tags i (l e)) (tags i (r e)) (wires i e))
  changed : Data i1
  changed = transport (λ i → Data i) (node , edge)
  data-path : PathP Data (node , edge) changed
  data-path = transport-filler (λ i → Data i) (node , edge)
  node′ = changed .fst
  edge′ = changed .snd

  node-beta : (v : V) → node′ v ≡ node v ∙ cong ray (labels v)
  node-beta v = lUnit (node′ v)
    ∙ Square→compPath (λ i j → data-path i .fst v j)

  module Before = O.Graph l r tag wire f node edge
  module After = O.Graph l r tag′ wire′ f node′ edge′
  cone : S → Before.Cones
  cone s = center s , weights s , laws s
  cone′ : S → After.Cones
  cone′ s = center s , weights′ s , laws′ s

  radial : (s : S) (z : G.Graph V E l r)
    → Before.section (cone s) z ≡ After.section (cone′ s) z
  radial s z i = O.Graph.section l r (tags i) (wires i) f
    (data-path i .fst) (data-path i .snd)
    (center s , weight-path s i , law-path s i) z

