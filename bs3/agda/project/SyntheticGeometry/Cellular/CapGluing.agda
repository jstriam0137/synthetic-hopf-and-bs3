{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.CapGluing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
import Cubical.Data.Sum as Sum
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
import Cubical.HITs.S1.Base as C
import SyntheticGeometry.Cellular.FlagPresentation as F

private
  variable
    ℓ : Level

-- A graph depends only on its vertices, directed edges and endpoints.
-- The original flag graph is identified with this graph by literal
-- vertex/edge constructors below, before any cap is attached.
data Graph (V E : Type ℓ) (l r : E → V) : Type ℓ where
  vertex : V → Graph V E l r
  edge : (e : E) → vertex (l e) ≡ vertex (r e)

cong-six : {A B : Type ℓ} {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : A}
  (f : A → B) (p₀ : x₀ ≡ x₁) (p₁ : x₁ ≡ x₂) (p₂ : x₂ ≡ x₃)
  (p₃ : x₃ ≡ x₄) (p₄ : x₄ ≡ x₅) (p₅ : x₅ ≡ x₆)
  → cong f (p₀ ∙ p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅)
  ≡ cong f p₀ ∙ cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ cong f p₄ ∙ cong f p₅
cong-six f p₀ p₁ p₂ p₃ p₄ p₅ =
  cong-∙ f p₀ (p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅)
  ∙ cong (cong f p₀ ∙_)
    (cong-∙ f p₁ (p₂ ∙ p₃ ∙ p₄ ∙ p₅)
    ∙ cong (cong f p₁ ∙_)
      (cong-∙ f p₂ (p₃ ∙ p₄ ∙ p₅)
      ∙ cong (cong f p₂ ∙_)
        (cong-∙ f p₃ (p₄ ∙ p₅)
        ∙ cong (cong f p₃ ∙_) (cong-∙ f p₄ p₅))))

module GraphWords {V E : Type ℓ} (l r : E → V) where
  word : (e₀ e₁ e₂ : E) → l e₀ ≡ l e₂ → r e₀ ≡ l e₁ → r e₁ ≡ r e₂
    → Path (Graph V E l r) (vertex (l e₀)) (vertex (l e₀))
  word e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ = edge e₀ ∙ cong vertex p₁₂ ∙ edge e₁
    ∙ cong vertex p₂₃ ∙ sym (edge e₂) ∙ sym (cong vertex p₀₁)

  circle : (e₀ e₁ e₂ : E) → l e₀ ≡ l e₂ → r e₀ ≡ l e₁ → r e₁ ≡ r e₂
    → C.S¹ → Graph V E l r
  circle e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ C.base = vertex (l e₀)
  circle e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ (C.loop j) = word e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ j

module FlagGraph (p : F.Presentation ℓ) where
  open F.Presentation p
  Plain = Graph Vertex Edge source target

  forget : F.Graph p → Plain
  forget (F.point v) = vertex v
  forget (F.edge e i) = edge e i

  restore : Plain → F.Graph p
  restore (vertex v) = F.point v
  restore (edge e i) = F.edge e i

  forget-restore : (x : Plain) → forget (restore x) ≡ x
  forget-restore (vertex _) = refl
  forget-restore (edge _ _) = refl

  restore-forget : (x : F.Graph p) → restore (forget x) ≡ x
  restore-forget (F.point _) = refl
  restore-forget (F.edge _ _) = refl

  graph-equiv : F.Graph p ≃ Plain
  graph-equiv = isoToEquiv (iso forget restore forget-restore restore-forget)

  module W = GraphWords source target
  boundary : Triangle × C.S¹ → Plain
  boundary (t , z) = W.circle (first t) (last t) (long t)
    (endpoint₀₁ t) (endpoint₁₂ t) (endpoint₂₃ t) z
  forget-word : (t : Triangle) → cong forget (F.boundary-word p t)
    ≡ W.word (first t) (last t) (long t) (endpoint₀₁ t) (endpoint₁₂ t) (endpoint₂₃ t)
  forget-word t = cong-six forget (F.edge (first t)) (cong F.point (endpoint₁₂ t))
    (F.edge (last t)) (cong F.point (endpoint₂₃ t))
    (sym (F.edge (long t))) (sym (cong F.point (endpoint₀₁ t)))
  forget-boundary : (z : Triangle × C.S¹) → forget (F.boundary-map p z) ≡ boundary z
  forget-boundary (t , C.base) = refl
  forget-boundary (t , C.loop j) k = forget-word t k j

  PlainRealization = P.Pushout boundary fst
  realization-equiv : F.Realization p ≃ PlainRealization
  realization-equiv = P.pushoutEquiv (F.boundary-map p) fst boundary fst
    (idEquiv _) graph-equiv (idEquiv _) (funExt forget-boundary) refl

module EdgeAttachment {V E : Type ℓ} (l r : E → V) where
  tip : E × Bool → V
  tip (e , true) = l e
  tip (e , false) = r e

  Attachment : Type ℓ
  Attachment = P.Pushout tip fst

  walk : (e : E) → Path Attachment (P.inl (l e)) (P.inl (r e))
  walk e = P.push (e , true) ∙ sym (P.push (e , false))

  to-attachment : Graph V E l r → Attachment
  to-attachment (vertex v) = P.inl v
  to-attachment (edge e i) = walk e i

  from-attachment : Attachment → Graph V E l r
  from-attachment (P.inl v) = vertex v
  from-attachment (P.inr e) = vertex (r e)
  from-attachment (P.push (e , true) i) = edge e i
  from-attachment (P.push (e , false) i) = vertex (r e)

  from-to : (x : Graph V E l r) → from-attachment (to-attachment x) ≡ x
  from-to (vertex v) = refl
  from-to (edge e i) j =
    (cong-∙ from-attachment (P.push (e , true)) (sym (P.push (e , false)))
      ∙ sym (rUnit (edge e))) j i

  to-from : (x : Attachment) → to-attachment (from-attachment x) ≡ x
  to-from (P.inl v) = refl
  to-from (P.inr e) = P.push (e , false)
  to-from (P.push (e , true) i) j =
    compPath-filler (P.push (e , true)) (sym (P.push (e , false))) (~ j) i
  to-from (P.push (e , false) i) j = P.push (e , false) (i ∧ j)

  graph-as-attachment : Graph V E l r ≃ Attachment
  graph-as-attachment = isoToEquiv (iso to-attachment from-attachment to-from from-to)

module Families {S Q : Type ℓ} (X : S → Type ℓ) (i : (s : S) → Q → X s) where
  edge₀ : S × Q → Q
  edge₀ = snd
  edge₁ : S × Q → Σ S X
  edge₁ (s , q) = s , i s q

  Glued : Type ℓ
  Glued = P.Pushout edge₀ edge₁

  region : (s : S) → X s → Glued
  region s x = P.inr (s , x)

  equator : Q → Glued
  equator = P.inl

  from-region : (s : S) (q : Q) → equator q ≡ region s (i s q)
  from-region s q = P.push (s , q)

  contract-caps : ((s : S) → isContr (X s)) → Glued ≃ J.join S Q
  contract-caps c = compEquiv
    (P.pushoutEquiv edge₀ edge₁ snd fst (idEquiv (S × Q))
      (idEquiv Q) (Σ-contractSnd c) refl refl)
    (compEquiv (P.symPushout snd fst) (J.joinPushout≃join S Q))

  contract-caps-pole : (c : (s : S) → isContr (X s)) (s : S) (x : X s)
    → fst (contract-caps c) (region s x) ≡ J.inl s
  contract-caps-pole c s x = refl

module Extend {S Q : Type ℓ} (X : S → Type ℓ) (i : (s : S) → Q → X s)
  (A B : S → Type ℓ) (f : (s : S) → A s → X s) (g : (s : S) → A s → B s) where
  module Old = Families X i
  Expanded : S → Type ℓ
  Expanded s = P.Pushout (f s) (g s)
  inside : (s : S) → Q → Expanded s
  inside s q = P.inl (i s q)
  module New = Families Expanded inside
  attach : Σ S A → Old.Glued
  attach (s , a) = Old.region s (f s a)
  coproduct-g : Σ S A → Σ S B
  coproduct-g (s , a) = s , g s a
  Extended : Type ℓ
  Extended = P.Pushout attach coproduct-g

  forward : Extended → New.Glued
  forward (P.inl (P.inl q)) = New.equator q
  forward (P.inl (P.inr (s , x))) = New.region s (P.inl x)
  forward (P.inl (P.push (s , q) j)) = New.from-region s q j
  forward (P.inr (s , b)) = New.region s (P.inr b)
  forward (P.push (s , a) j) = New.region s (P.push a j)

  backward : New.Glued → Extended
  backward (P.inl q) = P.inl (Old.equator q)
  backward (P.inr (s , P.inl x)) = P.inl (Old.region s x)
  backward (P.inr (s , P.inr b)) = P.inr (s , b)
  backward (P.inr (s , P.push a j)) = P.push (s , a) j
  backward (P.push (s , q) j) = P.inl (Old.from-region s q j)

  forward-backward : (x : New.Glued) → forward (backward x) ≡ x
  forward-backward (P.inl q) = refl
  forward-backward (P.inr (s , P.inl x)) = refl
  forward-backward (P.inr (s , P.inr b)) = refl
  forward-backward (P.inr (s , P.push a j)) = refl
  forward-backward (P.push (s , q) j) = refl

  backward-forward : (x : Extended) → backward (forward x) ≡ x
  backward-forward (P.inl (P.inl q)) = refl
  backward-forward (P.inl (P.inr (s , x))) = refl
  backward-forward (P.inl (P.push (s , q) j)) = refl
  backward-forward (P.inr (s , b)) = refl
  backward-forward (P.push (s , a) j) = refl

  extend-caps : Extended ≃ New.Glued
  extend-caps = isoToEquiv (iso forward backward forward-backward backward-forward)

module Seeds {S Q : Type ℓ} (V : S → Type ℓ) where
  Seed : S → Type ℓ
  Seed s = Q Sum.⊎ V s
  initial : (s : S) → Q → Seed s
  initial s = Sum.inl
  module G = Families Seed initial
  number-seed : (s : S) → Seed s → Q Sum.⊎ Σ S V
  number-seed s (Sum.inl q) = Sum.inl q
  number-seed s (Sum.inr v) = Sum.inr (s , v)

  out : G.Glued → Q Sum.⊎ Σ S V
  out (P.inl q) = Sum.inl q
  out (P.inr (s , x)) = number-seed s x
  out (P.push (s , q) j) = Sum.inl q
  enter : Q Sum.⊎ Σ S V → G.Glued
  enter (Sum.inl q) = G.equator q
  enter (Sum.inr (s , v)) = G.region s (Sum.inr v)

  out-enter : (x : Q Sum.⊎ Σ S V) → out (enter x) ≡ x
  out-enter (Sum.inl q) = refl
  out-enter (Sum.inr (s , v)) = refl
  enter-out : (x : G.Glued) → enter (out x) ≡ x
  enter-out (P.inl q) = refl
  enter-out (P.inr (s , Sum.inl q)) = G.from-region s q
  enter-out (P.inr (s , Sum.inr v)) = refl
  enter-out (P.push (s , q) j) k = G.from-region s q (j ∧ k)

  seed-gluing : G.Glued ≃ (Q Sum.⊎ Σ S V)
  seed-gluing = isoToEquiv (iso out enter out-enter enter-out)

-- Put the equatorial graph first and then attach the other edges. The
-- equivalence below records its vertex and edge actions explicitly.
module FilterGraph {V E X D : Type ℓ} (l r : E → V)
  (a b : D → V Sum.⊎ X) where
  Equator = Graph V E l r
  start finish : E Sum.⊎ D → V Sum.⊎ X
  start (Sum.inl e) = Sum.inl (l e)
  start (Sum.inr d) = a d
  finish (Sum.inl e) = Sum.inl (r e)
  finish (Sum.inr d) = b d
  Union = Graph (V Sum.⊎ X) (E Sum.⊎ D) start finish

  include-vertex : V Sum.⊎ X → Equator Sum.⊎ X
  include-vertex (Sum.inl v) = Sum.inl (vertex v)
  include-vertex (Sum.inr x) = Sum.inr x
  endpoint : D × Bool → V Sum.⊎ X
  endpoint (d , true) = a d
  endpoint (d , false) = b d
  cell-left : D × Bool → Equator Sum.⊎ X
  cell-left z = include-vertex (endpoint z)
  Filtered : Type ℓ
  Filtered = P.Pushout cell-left fst

  walk : (d : D) → Path Filtered (P.inl (include-vertex (a d))) (P.inl (include-vertex (b d)))
  walk d = P.push (d , true) ∙ sym (P.push (d , false))

  forward : Union → Filtered
  forward (vertex v) = P.inl (include-vertex v)
  forward (edge (Sum.inl e) j) = P.inl (Sum.inl (edge e j))
  forward (edge (Sum.inr d) j) = walk d j

  embed-equator : Equator → Union
  embed-equator (vertex v) = vertex (Sum.inl v)
  embed-equator (edge e j) = edge (Sum.inl e) j
  restore-vertex : Equator Sum.⊎ X → Union
  restore-vertex (Sum.inl q) = embed-equator q
  restore-vertex (Sum.inr x) = vertex (Sum.inr x)
  restored : (v : V Sum.⊎ X) → restore-vertex (include-vertex v) ≡ vertex v
  restored (Sum.inl v) = refl
  restored (Sum.inr x) = refl

  backward : Filtered → Union
  backward (P.inl v) = restore-vertex v
  backward (P.inr d) = vertex (b d)
  backward (P.push (d , true) j) = (restored (a d) ∙ edge (Sum.inr d)) j
  backward (P.push (d , false) j) = restored (b d) j

  equatorial : (q : Equator) → forward (embed-equator q) ≡ P.inl (Sum.inl q)
  equatorial (vertex v) = refl
  equatorial (edge e j) = refl
  filtered-refl : (v : Equator Sum.⊎ X) → forward (restore-vertex v) ≡ P.inl v
  filtered-refl (Sum.inl q) = equatorial q
  filtered-refl (Sum.inr x) = refl
  restored-refl : (v : V Sum.⊎ X)
    → cong forward (restored v) ≡ filtered-refl (include-vertex v)
  restored-refl (Sum.inl v) = refl
  restored-refl (Sum.inr x) = refl

  private
    cancel-tail : {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : z ≡ y)
      → (p ∙ sym q) ∙ q ≡ p
    cancel-tail p q = sym (assoc p (sym q) q)
      ∙ cong (p ∙_) (lCancel q) ∙ sym (rUnit p)

    add-cancel-tail : {A : Type ℓ} {w x y z : A}
      (h : w ≡ x) (p : x ≡ y) (q : z ≡ y)
      → (h ∙ (p ∙ sym q)) ∙ q ≡ h ∙ p
    add-cancel-tail h p q = sym (assoc h (p ∙ sym q) q)
      ∙ cong (h ∙_) (cancel-tail p q)

    back-edge-square : (d : D)
      → cong backward (walk d) ∙ restored (b d)
      ≡ restored (a d) ∙ edge (Sum.inr d)
    back-edge-square d =
      cong (_∙ restored (b d))
        (cong-∙ backward (P.push (d , true)) (sym (P.push (d , false))))
      ∙ cancel-tail (restored (a d) ∙ edge (Sum.inr d)) (restored (b d))

  backward-forward : (x : Union) → backward (forward x) ≡ x
  backward-forward (vertex v) = restored v
  backward-forward (edge (Sum.inl e) j) = refl
  backward-forward (edge (Sum.inr d) j) = compPath→Square (back-edge-square d) j

  private
    front-edge-square : (d : D)
      → cong forward (restored (a d) ∙ edge (Sum.inr d)) ∙ P.push (d , false)
      ≡ filtered-refl (include-vertex (a d)) ∙ P.push (d , true)
    front-edge-square d =
      cong (_∙ P.push (d , false))
        (cong-∙ forward (restored (a d)) (edge (Sum.inr d))
          ∙ cong (_∙ walk d) (restored-refl (a d)))
      ∙ add-cancel-tail (filtered-refl (include-vertex (a d)))
        (P.push (d , true)) (P.push (d , false))

  forward-backward : (x : Filtered) → forward (backward x) ≡ x
  forward-backward (P.inl v) = filtered-refl v
  forward-backward (P.inr d) = P.push (d , false)
  forward-backward (P.push (d , true) j) = compPath→Square (front-edge-square d) j
  forward-backward (P.push (d , false) j) = compPath→Square
    (cong (_∙ P.push (d , false)) (restored-refl (b d))) j

  filter-graph : Union ≃ Filtered
  filter-graph = isoToEquiv (iso forward backward forward-backward backward-forward)

module FilteredCaps {S V E : Type ℓ} (l r : E → V) (X D : S → Type ℓ)
  (a b : (s : S) → D s → V Sum.⊎ X s) where
  Equator = Graph V E l r
  module VertexSeeds = Seeds {Q = V} X
  module EquatorSeeds = Seeds {Q = Equator} X
  global-a global-b : Σ S D → V Sum.⊎ Σ S X
  global-a (s , d) = VertexSeeds.number-seed s (a s d)
  global-b (s , d) = VertexSeeds.number-seed s (b s d)
  module Cap (s : S) = FilterGraph l r (a s) (b s)
  module Whole = FilterGraph l r global-a global-b
  CapGraph : S → Type ℓ
  CapGraph s = Cap.Filtered s
  cap-equator : (s : S) → Equator → CapGraph s
  cap-equator s q = P.inl (Sum.inl q)
  module CapFamily = Families CapGraph cap-equator

  module ExpandedSeeds = Extend EquatorSeeds.Seed EquatorSeeds.initial
    (λ s → D s × Bool) D (λ s → Cap.cell-left s) (λ s → fst)

  number-include : (s : S) (z : V Sum.⊎ X s)
    → EquatorSeeds.number-seed s (Cap.include-vertex s z)
    ≡ Whole.include-vertex (VertexSeeds.number-seed s z)
  number-include s (Sum.inl v) = refl
  number-include s (Sum.inr x) = refl

  sigma-pair-Iso : Iso (Σ[ s ∈ S ] (D s × Bool)) ((Σ S D) × Bool)
  sigma-pair-Iso .Iso.fun (s , d , t) = (s , d) , t
  sigma-pair-Iso .Iso.inv ((s , d) , t) = s , d , t
  sigma-pair-Iso .Iso.sec ((s , d) , t) = refl
  sigma-pair-Iso .Iso.ret (s , d , t) = refl
  sigma-pair = isoToEquiv sigma-pair-Iso

  raw-eq : (z : Σ[ s ∈ S ] (D s × Bool))
    → EquatorSeeds.out (ExpandedSeeds.attach z)
    ≡ Whole.cell-left (fst sigma-pair z)
  raw-eq (s , d , true) = number-include s (a s d)
  raw-eq (s , d , false) = number-include s (b s d)

  align : ExpandedSeeds.Extended ≃ Whole.Filtered
  align = P.pushoutEquiv ExpandedSeeds.attach ExpandedSeeds.coproduct-g
    Whole.cell-left fst sigma-pair EquatorSeeds.seed-gluing (idEquiv (Σ S D))
    (funExt raw-eq) refl

  filtered-caps : CapFamily.Glued ≃ Whole.Filtered
  filtered-caps = compEquiv (invEquiv ExpandedSeeds.extend-caps) align

  filtered-cap-center : (s : S) (d : D s)
    → fst filtered-caps (CapFamily.region s (P.inr d)) ≡ P.inr (s , d)
  filtered-cap-center s d = refl
  filtered-cap-node : (s : S) (z : Equator Sum.⊎ X s)
    → fst filtered-caps (CapFamily.region s (P.inl z))
    ≡ P.inl (EquatorSeeds.number-seed s z)
  filtered-cap-node s z = refl

  labeled-side : (s : S) → D s × Bool → (Σ S D) × Bool
  labeled-side s (d , t) = (s , d) , t
  agree-side : (s : S) (z : D s × Bool)
    → EquatorSeeds.number-seed s (Cap.cell-left s z)
    ≡ Whole.cell-left (labeled-side s z)
  agree-side s (d , true) = number-include s (a s d)
  agree-side s (d , false) = number-include s (b s d)
  extend-graph : (s : S) → Cap.Filtered s → Whole.Filtered
  extend-graph s = P.Pushout→ (Cap.cell-left s) fst Whole.cell-left fst
    (labeled-side s) (EquatorSeeds.number-seed s) (λ d → s , d)
    (funExt (agree-side s)) refl

  cap-graph-beta : (s : S) (x : Cap.Filtered s)
    → fst filtered-caps (CapFamily.region s x) ≡ extend-graph s x
  cap-graph-beta s (P.inl z) = refl
  cap-graph-beta s (P.inr d) = refl
  cap-graph-beta s (P.push (d , true) j) = refl
  cap-graph-beta s (P.push (d , false) j) = refl

  subedge : (s : S) → E Sum.⊎ D s → E Sum.⊎ Σ S D
  subedge s (Sum.inl e) = Sum.inl e
  subedge s (Sum.inr d) = Sum.inr (s , d)
  include-cap-graph : (s : S) → Cap.Union s → Whole.Union
  include-cap-graph s (vertex z) = vertex (VertexSeeds.number-seed s z)
  include-cap-graph s (edge (Sum.inl e) j) = edge (Sum.inl e) j
  include-cap-graph s (edge (Sum.inr d) j) = edge (Sum.inr (s , d)) j

  private
    extend-side : (s : S) (z : D s × Bool)
      → cong (extend-graph s) (P.push z)
      ≡ cong P.inl (agree-side s z) ∙ P.push (labeled-side s z)
    extend-side s z = doubleCompPath-elim _ _ refl
      ∙ sym (rUnit _)

    paths-cross : {Y : Type ℓ} {x y z x' y' : Y}
      (p : x ≡ x') (q : y ≡ y') (u : x' ≡ z) (v : y' ≡ z)
      → ((p ∙ u) ∙ sym (q ∙ v)) ∙ q ≡ p ∙ (u ∙ sym v)
    paths-cross p q u v =
      cong (λ k → ((p ∙ u) ∙ k) ∙ q) (symDistr q v)
      ∙ cong (_∙ q) (assoc (p ∙ u) (sym v) (sym q))
      ∙ sym (assoc ((p ∙ u) ∙ sym v) (sym q) q)
      ∙ cong (((p ∙ u) ∙ sym v) ∙_) (lCancel q)
      ∙ sym (rUnit ((p ∙ u) ∙ sym v))
      ∙ sym (assoc p u (sym v))

    off-edge-square : (s : S) (d : D s)
      → cong (extend-graph s) (Cap.walk s d)
          ∙ cong P.inl (number-include s (b s d))
      ≡ cong P.inl (number-include s (a s d)) ∙ Whole.walk (s , d)
    off-edge-square s d =
      cong (_∙ cong P.inl (number-include s (b s d)))
        (cong-∙ (extend-graph s) (P.push (d , true)) (sym (P.push (d , false)))
          ∙ cong₂ (λ (u : Path Whole.Filtered
                         (P.inl (EquatorSeeds.number-seed s (Cap.cell-left s (d , true)))) (P.inr (s , d)))
                     (v : Path Whole.Filtered
                         (P.inl (EquatorSeeds.number-seed s (Cap.cell-left s (d , false)))) (P.inr (s , d)))
                     → u ∙ sym v)
              (extend-side s (d , true)) (extend-side s (d , false)))
      ∙ paths-cross (cong P.inl (number-include s (a s d)))
        (cong P.inl (number-include s (b s d)))
        (P.push ((s , d) , true)) (P.push ((s , d) , false))

  sort-commutes : (s : S) (x : Cap.Union s)
    → extend-graph s (Cap.forward s x) ≡ Whole.forward (include-cap-graph s x)
  sort-commutes s (vertex z) = cong P.inl (number-include s z)
  sort-commutes s (edge (Sum.inl e) j) = refl
  sort-commutes s (edge (Sum.inr d) j) = compPath→Square (off-edge-square s d) j

  sorted-cap-graph : (s : S) (x : Cap.Union s)
    → fst filtered-caps (CapFamily.region s (Cap.forward s x))
    ≡ Whole.forward (include-cap-graph s x)
  sorted-cap-graph s x = cap-graph-beta s (Cap.forward s x) ∙ sort-commutes s x

  module Faces (T : S → Type ℓ) (Z : Type₀)
    (boundary : (s : S) → T s × Z → CapGraph s) where
    Closed : S → Type ℓ
    Closed s = P.Pushout (boundary s) fst
    in-closed : (s : S) → Equator → Closed s
    in-closed s q = P.inl (cap-equator s q)
    module ClosedFamily = Families Closed in-closed
    module Expand = Extend CapGraph cap-equator (λ s → T s × Z) T boundary (λ s → fst)
    world-boundary : (Σ[ s ∈ S ] (T s × Z)) → Whole.Filtered
    world-boundary (s , t) = fst filtered-caps (CapFamily.region s (boundary s t))
    Assembled = P.Pushout world-boundary Expand.coproduct-g

    cap-decomposition : Assembled ≃ ClosedFamily.Glued
    cap-decomposition = compEquiv
      (P.pushoutEquiv world-boundary Expand.coproduct-g Expand.attach Expand.coproduct-g
        (idEquiv _) (invEquiv filtered-caps) (idEquiv _)
        (funExt λ z → retEq filtered-caps (Expand.attach z)) refl)
      Expand.extend-caps

    polar-chart : ((s : S) → isContr (Closed s)) → Assembled ≃ J.join S Equator
    polar-chart disks = compEquiv cap-decomposition (ClosedFamily.contract-caps disks)

    polar-chart-region : (disks : (s : S) → isContr (Closed s)) (s : S) (x : CapGraph s)
      → fst (polar-chart disks) (P.inl (fst filtered-caps (CapFamily.region s x))) ≡ J.inl s
    polar-chart-region disks s x = cong
      (λ q → fst (ClosedFamily.contract-caps disks) (Expand.forward (P.inl q)))
      (retEq filtered-caps (CapFamily.region s x))

  module RawFaces (T : S → Type ℓ) (Z : Type₀)
    (bd : (s : S) → T s × Z → Cap.Union s) where
    RawCap : S → Type ℓ
    RawCap s = P.Pushout (bd s) fst
    raw-boundary : (Σ[ s ∈ S ] (T s × Z)) → Whole.Union
    raw-boundary (s , z) = include-cap-graph s (bd s z)
    raw-right : (Σ[ s ∈ S ] (T s × Z)) → Σ S T
    raw-right (s , t , z) = s , t
    RawTotal = P.Pushout raw-boundary raw-right
    boundary : (s : S) → T s × Z → CapGraph s
    boundary s z = Cap.forward s (bd s z)
    module FilteredFaces = Faces T Z boundary

    cap-sort : (s : S) → RawCap s ≃ FilteredFaces.Closed s
    cap-sort s = P.pushoutEquiv (bd s) fst (boundary s) fst
      (idEquiv _) (Cap.filter-graph s) (idEquiv _) refl refl
    total-sort : RawTotal ≃ FilteredFaces.Assembled
    total-sort = P.pushoutEquiv raw-boundary raw-right
      FilteredFaces.world-boundary raw-right
      (idEquiv _) Whole.filter-graph (idEquiv _)
      (funExt λ { (s , z) → sym (sorted-cap-graph s (bd s z)) }) refl

    raw-polar-chart : ((s : S) → isContr (RawCap s)) → RawTotal ≃ J.join S Equator
    raw-polar-chart disks = compEquiv total-sort
      (FilteredFaces.polar-chart (λ s → isOfHLevelRespectEquiv 0 (cap-sort s) (disks s)))

    raw-polar-chart-pole : (disks : (s : S) → isContr (RawCap s)) (s : S) (x : X s)
      → fst (raw-polar-chart disks) (P.inl (vertex (Sum.inr (s , x)))) ≡ J.inl s
    raw-polar-chart-pole disks s x = FilteredFaces.polar-chart-region
      (λ t → isOfHLevelRespectEquiv 0 (cap-sort t) (disks t)) s (P.inl (Sum.inr x))

  module SplitFlags (T : S → Type ℓ)
    (e₀ e₁ e₂ : (s : S) → T s → E Sum.⊎ D s)
    (p₀₁ : (s : S) (t : T s) → Cap.start s (e₀ s t) ≡ Cap.start s (e₂ s t))
    (p₁₂ : (s : S) (t : T s) → Cap.finish s (e₀ s t) ≡ Cap.start s (e₁ s t))
    (p₂₃ : (s : S) (t : T s) → Cap.finish s (e₁ s t) ≡ Cap.finish s (e₂ s t)) where

    cap-presentation : (s : S) → F.Presentation ℓ
    F.Presentation.Vertex (cap-presentation s) = V Sum.⊎ X s
    F.Presentation.Edge (cap-presentation s) = E Sum.⊎ D s
    F.Presentation.Triangle (cap-presentation s) = T s
    F.Presentation.source (cap-presentation s) = Cap.start s
    F.Presentation.target (cap-presentation s) = Cap.finish s
    F.Presentation.first (cap-presentation s) = e₀ s
    F.Presentation.last (cap-presentation s) = e₁ s
    F.Presentation.long (cap-presentation s) = e₂ s
    F.Presentation.endpoint₀₁ (cap-presentation s) = p₀₁ s
    F.Presentation.endpoint₁₂ (cap-presentation s) = p₁₂ s
    F.Presentation.endpoint₂₃ (cap-presentation s) = p₂₃ s

    source-path : (s : S) (e f : E Sum.⊎ D s) → Cap.start s e ≡ Cap.start s f
      → Whole.start (subedge s e) ≡ Whole.start (subedge s f)
    source-path s (Sum.inl e) (Sum.inl f) p = cong (VertexSeeds.number-seed s) p
    source-path s (Sum.inl e) (Sum.inr f) p = cong (VertexSeeds.number-seed s) p
    source-path s (Sum.inr e) (Sum.inl f) p = cong (VertexSeeds.number-seed s) p
    source-path s (Sum.inr e) (Sum.inr f) p = cong (VertexSeeds.number-seed s) p
    target-source-path : (s : S) (e f : E Sum.⊎ D s) → Cap.finish s e ≡ Cap.start s f
      → Whole.finish (subedge s e) ≡ Whole.start (subedge s f)
    target-source-path s (Sum.inl e) (Sum.inl f) p = cong (VertexSeeds.number-seed s) p
    target-source-path s (Sum.inl e) (Sum.inr f) p = cong (VertexSeeds.number-seed s) p
    target-source-path s (Sum.inr e) (Sum.inl f) p = cong (VertexSeeds.number-seed s) p
    target-source-path s (Sum.inr e) (Sum.inr f) p = cong (VertexSeeds.number-seed s) p
    target-path : (s : S) (e f : E Sum.⊎ D s) → Cap.finish s e ≡ Cap.finish s f
      → Whole.finish (subedge s e) ≡ Whole.finish (subedge s f)
    target-path s (Sum.inl e) (Sum.inl f) p = cong (VertexSeeds.number-seed s) p
    target-path s (Sum.inl e) (Sum.inr f) p = cong (VertexSeeds.number-seed s) p
    target-path s (Sum.inr e) (Sum.inl f) p = cong (VertexSeeds.number-seed s) p
    target-path s (Sum.inr e) (Sum.inr f) p = cong (VertexSeeds.number-seed s) p

    total-presentation : F.Presentation ℓ
    F.Presentation.Vertex total-presentation = V Sum.⊎ Σ S X
    F.Presentation.Edge total-presentation = E Sum.⊎ Σ S D
    F.Presentation.Triangle total-presentation = Σ S T
    F.Presentation.source total-presentation = Whole.start
    F.Presentation.target total-presentation = Whole.finish
    F.Presentation.first total-presentation (s , t) = subedge s (e₀ s t)
    F.Presentation.last total-presentation (s , t) = subedge s (e₁ s t)
    F.Presentation.long total-presentation (s , t) = subedge s (e₂ s t)
    F.Presentation.endpoint₀₁ total-presentation (s , t) = source-path s (e₀ s t) (e₂ s t) (p₀₁ s t)
    F.Presentation.endpoint₁₂ total-presentation (s , t) = target-source-path s (e₀ s t) (e₁ s t) (p₁₂ s t)
    F.Presentation.endpoint₂₃ total-presentation (s , t) = target-path s (e₁ s t) (e₂ s t) (p₂₃ s t)

    module CapFlag (s : S) = FlagGraph (cap-presentation s)
    module WholeFlag = FlagGraph total-presentation
    module CapWord (s : S) = GraphWords (Cap.start s) (Cap.finish s)
    module WholeWord = GraphWords Whole.start Whole.finish

    circle-image : (s : S) (e f g : E Sum.⊎ D s)
      (q₀₁ : Cap.start s e ≡ Cap.start s g)
      (q₁₂ : Cap.finish s e ≡ Cap.start s f)
      (q₂₃ : Cap.finish s f ≡ Cap.finish s g) (z : C.S¹)
      → WholeWord.circle (subedge s e) (subedge s f) (subedge s g)
          (source-path s e g q₀₁) (target-source-path s e f q₁₂)
          (target-path s f g q₂₃) z
        ≡ include-cap-graph s (CapWord.circle s e f g q₀₁ q₁₂ q₂₃ z)
    circle-image s (Sum.inl e) f g q₀₁ q₁₂ q₂₃ C.base = refl
    circle-image s (Sum.inr e) f g q₀₁ q₁₂ q₂₃ C.base = refl
    circle-image s (Sum.inl e) (Sum.inl f) (Sum.inl g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inl e)) (cong vertex q₁₂)
        (edge (Sum.inl f)) (cong vertex q₂₃) (sym (edge (Sum.inl g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inl e) (Sum.inl f) (Sum.inr g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inl e)) (cong vertex q₁₂)
        (edge (Sum.inl f)) (cong vertex q₂₃) (sym (edge (Sum.inr g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inl e) (Sum.inr f) (Sum.inl g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inl e)) (cong vertex q₁₂)
        (edge (Sum.inr f)) (cong vertex q₂₃) (sym (edge (Sum.inl g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inl e) (Sum.inr f) (Sum.inr g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inl e)) (cong vertex q₁₂)
        (edge (Sum.inr f)) (cong vertex q₂₃) (sym (edge (Sum.inr g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inr e) (Sum.inl f) (Sum.inl g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inr e)) (cong vertex q₁₂)
        (edge (Sum.inl f)) (cong vertex q₂₃) (sym (edge (Sum.inl g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inr e) (Sum.inl f) (Sum.inr g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inr e)) (cong vertex q₁₂)
        (edge (Sum.inl f)) (cong vertex q₂₃) (sym (edge (Sum.inr g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inr e) (Sum.inr f) (Sum.inl g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inr e)) (cong vertex q₁₂)
        (edge (Sum.inr f)) (cong vertex q₂₃) (sym (edge (Sum.inl g)))
        (sym (cong vertex q₀₁)) (~ k) j
    circle-image s (Sum.inr e) (Sum.inr f) (Sum.inr g) q₀₁ q₁₂ q₂₃ (C.loop j) k =
      cong-six (include-cap-graph s) (edge (Sum.inr e)) (cong vertex q₁₂)
        (edge (Sum.inr f)) (cong vertex q₂₃) (sym (edge (Sum.inr g)))
        (sym (cong vertex q₀₁)) (~ k) j

    boundary-image : (s : S) (t : T s) (z : C.S¹)
      → WholeFlag.boundary ((s , t) , z)
        ≡ include-cap-graph s (CapFlag.boundary s (t , z))
    boundary-image s t = circle-image s (e₀ s t) (e₁ s t) (e₂ s t)
      (p₀₁ s t) (p₁₂ s t) (p₂₃ s t)

    module Raw = RawFaces T C.S¹ (λ s → CapFlag.boundary s)

    sigma-circle-Iso : Iso ((Σ S T) × C.S¹) (Σ[ s ∈ S ] (T s × C.S¹))
    Iso.fun sigma-circle-Iso ((s , t) , z) = s , t , z
    Iso.inv sigma-circle-Iso (s , t , z) = (s , t) , z
    Iso.sec sigma-circle-Iso _ = refl
    Iso.ret sigma-circle-Iso _ = refl

    whole-to-raw : F.Realization total-presentation ≃ Raw.RawTotal
    whole-to-raw = P.pushoutEquiv (F.boundary-map total-presentation) fst
      Raw.raw-boundary Raw.raw-right (isoToEquiv sigma-circle-Iso)
      WholeFlag.graph-equiv (idEquiv _)
      (funExt λ { ((s , t) , z) → WholeFlag.forget-boundary ((s , t) , z)
        ∙ boundary-image s t z }) refl

    closed-cap-disks : ((s : S) → isContr (F.Realization (cap-presentation s)))
      → (s : S) → isContr (Raw.RawCap s)
    closed-cap-disks disks s = isOfHLevelRespectEquiv 0
      (CapFlag.realization-equiv s) (disks s)

    split-flag-chart : ((s : S) → isContr (F.Realization (cap-presentation s)))
      → F.Realization total-presentation ≃ J.join S Equator
    split-flag-chart disks = compEquiv whole-to-raw
      (Raw.raw-polar-chart (closed-cap-disks disks))

    split-chart-pole : (disks : (s : S) → isContr (F.Realization (cap-presentation s)))
      (s : S) (x : X s)
      → fst (split-flag-chart disks) (F.realization-vertex (Sum.inr (s , x))) ≡ J.inl s
    split-chart-pole disks s x = Raw.raw-polar-chart-pole (closed-cap-disks disks) s x
