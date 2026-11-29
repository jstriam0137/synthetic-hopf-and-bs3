{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ColoredCaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Fibration using (totalEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (Unit; Unit*; tt; tt*; isSetUnit)
open import Cubical.Data.Empty using (⊥*)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagSubcomplex as Subcomplex
import SyntheticGeometry.Cellular.CapGluing as G
import Cubical.HITs.Join as Join

private
  variable
    ℓ ℓ' : Level

open import SyntheticGeometry.Cellular.CapLabels public

-- Sort every incidence label by its actual cap label.  No geometric
-- realization, contraction, or attaching map is supplied as sorting data.
module Sorted {S : Type ℓ} (set-S : isSet S)
  (original : F.Presentation ℓ) (set-vertices : isSet (F.Presentation.Vertex original))
  (label : F.Presentation.Vertex original → cap_label S)
  (edge-ok : (e : F.Presentation.Edge original)
    → compatible (label (F.Presentation.source original e))
      (label (F.Presentation.target original e)))
  (face-ok : (t : F.Presentation.Triangle original)
    → meets_cap (label (F.Presentation.source original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.last original t)))) where

  open F.Presentation original
  module Vertices = Partition set-S label

  edge-label : Edge → cap_label S
  edge-label e = union (label (source e)) (label (target e))
  module Edges = Partition set-S edge-label

  bound-left : (e : Edge) → fits (edge-label e) (label (source e))
  bound-left e = covers-left (label (source e)) (label (target e))
  bound-right : (e : Edge) → fits (edge-label e) (label (target e))
  bound-right e = covers-right (label (source e)) (label (target e)) (edge-ok e)

  choice : (t : Triangle) → Σ[ s ∈ S ]
    (fits (inl s) (label (source (first t))) ×
      (fits (inl s) (label (target (first t))) × fits (inl s) (label (target (last t)))))
  choice t = choose (label (source (first t))) (label (target (first t)))
    (label (target (last t))) (edge-ok (first t))
    (subst2 compatible (sym (cong label (endpoint₀₁ t)))
      (sym (cong label (endpoint₂₃ t))) (edge-ok (long t)))
    (subst (λ v → compatible (label v) (label (target (last t))))
      (sym (endpoint₁₂ t)) (edge-ok (last t))) (face-ok t)

  face-label : Triangle → S
  face-label t = choice t .fst

  bound₀ : (t : Triangle) → fits (inl (face-label t)) (edge-label (first t))
  bound₀ t = covers _ _ _ (choice t .snd .fst) (choice t .snd .snd .fst)
  bound₁ : (t : Triangle) → fits (inl (face-label t)) (edge-label (last t))
  bound₁ t = covers _ _ _
    (subst (λ v → fits (inl (face-label t)) (label v)) (endpoint₁₂ t)
      (choice t .snd .snd .fst)) (choice t .snd .snd .snd)
  bound₂ : (t : Triangle) → fits (inl (face-label t)) (edge-label (long t))
  bound₂ t = covers _ _ _
    (subst (λ v → fits (inl (face-label t)) (label v)) (endpoint₀₁ t)
      (choice t .snd .fst))
    (subst (λ v → fits (inl (face-label t)) (label v)) (endpoint₂₃ t)
      (choice t .snd .snd .snd))

  pole-faces : S → Type ℓ
  pole-faces s = fiber face-label s

  left right : Edges.zero → Vertices.zero
  left (e , p) = source e , eq-root (label (source e))
    (subst (λ z → fits z (label (source e))) p (bound-left e))
  right (e , p) = target e , eq-root (label (target e))
    (subst (λ z → fits z (label (target e))) p (bound-right e))

  cap-left cap-right : (s : S) → Edges.disk s → Vertices.zero ⊎ Vertices.disk s
  cap-left s (e , p) = Vertices.enter s (source e)
    (subst (λ z → fits z (label (source e))) p (bound-left e))
  cap-right s (e , p) = Vertices.enter s (target e)
    (subst (λ z → fits z (label (target e))) p (bound-right e))

  module Cap (s : S) = G.FilterGraph left right (cap-left s) (cap-right s)
  start finish : (s : S) → Edges.zero ⊎ Edges.disk s → Vertices.zero ⊎ Vertices.disk s
  start = Cap.start
  finish = Cap.finish

  start-readback : (s : S) (e : Edges.zero ⊎ Edges.disk s)
    → Vertices.erase s (start s e) ≡ source (Edges.erase s e)
  start-readback s (inl e) = refl
  start-readback s (inr (e , p)) = Vertices.erase-enter s (source e) _

  finish-readback : (s : S) (e : Edges.zero ⊎ Edges.disk s)
    → Vertices.erase s (finish s e) ≡ target (Edges.erase s e)
  finish-readback s (inl e) = refl
  finish-readback s (inr (e , p)) = Vertices.erase-enter s (target e) _

  triangle-edge : (s : S) (t : pole-faces s) (f : Triangle → Edge)
    → ((t : Triangle) → fits (inl (face-label t)) (edge-label (f t)))
    → Edges.zero ⊎ Edges.disk s
  triangle-edge s (t , p) f bound = Edges.enter s (f t)
    (subst (λ u → fits (inl u) (edge-label (f t))) p (bound t))

  first-edge last-edge long-edge : (s : S) → pole-faces s → Edges.zero ⊎ Edges.disk s
  first-edge s t = triangle-edge s t first bound₀
  last-edge s t = triangle-edge s t last bound₁
  long-edge s t = triangle-edge s t long bound₂

  first-readback : (s : S) (t : pole-faces s) → Edges.erase s (first-edge s t) ≡ first (t .fst)
  first-readback s (t , p) = Edges.erase-enter s (first t) _
  last-readback : (s : S) (t : pole-faces s) → Edges.erase s (last-edge s t) ≡ last (t .fst)
  last-readback s (t , p) = Edges.erase-enter s (last t) _
  long-readback : (s : S) (t : pole-faces s) → Edges.erase s (long-edge s t) ≡ long (t .fst)
  long-readback s (t , p) = Edges.erase-enter s (long t) _

  p₀₁ : (s : S) (t : pole-faces s) → start s (first-edge s t) ≡ start s (long-edge s t)
  p₀₁ s t = Vertices.erase-injective s (start s (first-edge s t)) (start s (long-edge s t))
    (start-readback s (first-edge s t) ∙ cong source (first-readback s t)
      ∙ endpoint₀₁ (t .fst) ∙ sym (cong source (long-readback s t))
      ∙ sym (start-readback s (long-edge s t)))
  p₁₂ : (s : S) (t : pole-faces s) → finish s (first-edge s t) ≡ start s (last-edge s t)
  p₁₂ s t = Vertices.erase-injective s (finish s (first-edge s t)) (start s (last-edge s t))
    (finish-readback s (first-edge s t) ∙ cong target (first-readback s t)
      ∙ endpoint₁₂ (t .fst) ∙ sym (cong source (last-readback s t))
      ∙ sym (start-readback s (last-edge s t)))
  p₂₃ : (s : S) (t : pole-faces s) → finish s (last-edge s t) ≡ finish s (long-edge s t)
  p₂₃ s t = Vertices.erase-injective s (finish s (last-edge s t)) (finish s (long-edge s t))
    (finish-readback s (last-edge s t) ∙ cong target (last-readback s t)
      ∙ endpoint₂₃ (t .fst) ∙ sym (cong target (long-readback s t))
      ∙ sym (finish-readback s (long-edge s t)))

  module Caps = G.FilteredCaps left right Vertices.disk Edges.disk cap-left cap-right
  module Split = Caps.SplitFlags pole-faces first-edge last-edge long-edge p₀₁ p₁₂ p₂₃

  cap-presentation : S → F.Presentation ℓ
  cap-presentation = Split.cap-presentation

  total-presentation : F.Presentation ℓ
  total-presentation = Split.total-presentation

  cap-vertices-set : (s : S) → isSet (F.Presentation.Vertex (cap-presentation s))
  cap-vertices-set s = Sum.isSet⊎
    (isSetΣ set-vertices (λ v → isProp→isSet (Vertices.label-set (label v) (inr tt))))
    (isSetΣ set-vertices (λ v → isProp→isSet (Vertices.label-set (label v) (inl s))))

  total-vertices-set : isSet (F.Presentation.Vertex total-presentation)
  total-vertices-set = Sum.isSet⊎
    (isSetΣ set-vertices (λ v → isProp→isSet (Vertices.label-set (label v) (inr tt))))
    (isSetΣ set-S λ s →
      isSetΣ set-vertices (λ v → isProp→isSet (Vertices.label-set (label v) (inl s))))

  vertex-number-readback : (s : S) (v : Vertices.zero ⊎ Vertices.disk s)
    → Vertices.all-labels .fst (G.Seeds.number-seed Vertices.disk s v) ≡ Vertices.erase s v
  vertex-number-readback s (inl v) = refl
  vertex-number-readback s (inr v) = refl

  edge-number-readback : (s : S) (e : Edges.zero ⊎ Edges.disk s)
    → Edges.all-labels .fst (Caps.subedge s e) ≡ Edges.erase s e
  edge-number-readback s (inl e) = refl
  edge-number-readback s (inr e) = refl

  sorted-relabelling : F.Relabelling total-presentation original
  F.Relabelling.vertices sorted-relabelling = Vertices.all-labels
  F.Relabelling.edges sorted-relabelling = Edges.all-labels
  F.Relabelling.triangles sorted-relabelling = invEquiv (totalEquiv face-label)
  F.Relabelling.source-natural sorted-relabelling (inl e) = refl
  F.Relabelling.source-natural sorted-relabelling (inr (s , e)) =
    vertex-number-readback s (cap-left s e) ∙ start-readback s (inr e)
  F.Relabelling.target-natural sorted-relabelling (inl e) = refl
  F.Relabelling.target-natural sorted-relabelling (inr (s , e)) =
    vertex-number-readback s (cap-right s e) ∙ finish-readback s (inr e)
  F.Relabelling.first-natural sorted-relabelling (s , t) =
    edge-number-readback s (first-edge s t) ∙ first-readback s t
  F.Relabelling.last-natural sorted-relabelling (s , t) =
    edge-number-readback s (last-edge s t) ∙ last-readback s t
  F.Relabelling.long-natural sorted-relabelling (s , t) =
    edge-number-readback s (long-edge s t) ∙ long-readback s t

  sorted-presentation-path : total-presentation ≡ original
  sorted-presentation-path = F.presentation-path sorted-relabelling total-vertices-set

  sorted-realization : F.Realization total-presentation ≃ F.Realization original
  sorted-realization = F.relabel-realization sorted-relabelling total-vertices-set

  sorted-pole-back : (s : S) (v : Vertex) (h : label v ≡ inl s)
    → invEq sorted-realization (F.realization-vertex v)
      ≡ F.realization-vertex (inr (s , v , h))
  sorted-pole-back s v h = cong (invEq sorted-realization)
    (sym (F.relabel-vertex-beta sorted-relabelling total-vertices-set (inr (s , v , h))))
    ∙ retEq sorted-realization (F.realization-vertex (inr (s , v , h)))

  Equator : Type ℓ
  Equator = G.Graph Vertices.zero Edges.zero left right

  colored-chart : ((s : S) → isContr (F.Realization (cap-presentation s)))
    → F.Realization original ≃ Join.join S Equator
  colored-chart disks = compEquiv (invEquiv sorted-realization) (Split.split-flag-chart disks)

  colored-chart-pole : (disks : (s : S) → isContr (F.Realization (cap-presentation s)))
    (s : S) (v : Vertex) (h : label v ≡ inl s)
    → colored-chart disks .fst (F.realization-vertex v) ≡ Join.inl s
  colored-chart-pole disks s v h =
    cong (Split.split-flag-chart disks .fst) (sorted-pole-back s v h)
      ∙ Split.split-chart-pole disks s (v , h)

  module Closed (decide : Discrete S) where
    module Raw (s : S) = Subcomplex.Subcomplex original (keep decide label s)

    vertex-equivalence : (s : S) → F.Presentation.Vertex (cap-presentation s) ≃ Raw.Vertices s
    vertex-equivalence s = Vertices.closed-labels s (Raw.Present s)
      (Raw.present-prop s) (keep-spec decide label s)

    edge-spec : (s : S) (e : Edge)
      → (fits (inl s) (edge-label e) → Raw.EdgePresent s e)
        × (Raw.EdgePresent s e → fits (inl s) (edge-label e))
    edge-spec s e =
      (λ h → keep-spec decide label s (source e) .fst (fits-trans _ _ _ h (bound-left e)) ,
        keep-spec decide label s (target e) .fst (fits-trans _ _ _ h (bound-right e))) ,
      (λ { (x , y) → covers _ _ _
        (keep-spec decide label s (source e) .snd x)
        (keep-spec decide label s (target e) .snd y) })

    edge-equivalence : (s : S) → F.Presentation.Edge (cap-presentation s) ≃ Raw.Edges s
    edge-equivalence s = Edges.closed-labels s (Raw.EdgePresent s)
      (Raw.edge-prop s) (edge-spec s)

    triangle-equivalence : (s : S) → pole-faces s ≃ Raw.Triangles s
    triangle-equivalence s = isoToEquiv isom
      where
      isom : Iso (pole-faces s) (Raw.Triangles s)
      Iso.fun isom (t , p) = t ,
        keep-spec decide label s (source (first t)) .fst
          (subst (λ u → fits (inl u) (label (source (first t)))) p (choice t .snd .fst)) ,
        keep-spec decide label s (target (first t)) .fst
          (subst (λ u → fits (inl u) (label (target (first t)))) p (choice t .snd .snd .fst)) ,
        keep-spec decide label s (target (last t)) .fst
          (subst (λ u → fits (inl u) (label (target (last t)))) p (choice t .snd .snd .snd))
      Iso.inv isom (t , x , y , z) = t , unique-side (face-label t) s
        (label (source (first t))) (label (target (first t))) (label (target (last t)))
        (face-ok t) (choice t .snd .fst) (choice t .snd .snd .fst) (choice t .snd .snd .snd)
        (keep-spec decide label s (source (first t)) .snd x)
        (keep-spec decide label s (target (first t)) .snd y)
        (keep-spec decide label s (target (last t)) .snd z)
      Iso.sec isom (t , h) = Σ≡Prop (Raw.triangle-prop s) refl
      Iso.ret isom (t , p) = Σ≡Prop (λ t → set-S (face-label t) s) refl

    cap-relabelling : (s : S) → F.Relabelling (cap-presentation s) (Raw.presentation s)
    F.Relabelling.vertices (cap-relabelling s) = vertex-equivalence s
    F.Relabelling.edges (cap-relabelling s) = edge-equivalence s
    F.Relabelling.triangles (cap-relabelling s) = triangle-equivalence s
    F.Relabelling.source-natural (cap-relabelling s) e = Σ≡Prop (Raw.present-prop s) (start-readback s e)
    F.Relabelling.target-natural (cap-relabelling s) e = Σ≡Prop (Raw.present-prop s) (finish-readback s e)
    F.Relabelling.first-natural (cap-relabelling s) t = Σ≡Prop (Raw.edge-prop s) (first-readback s t)
    F.Relabelling.last-natural (cap-relabelling s) t = Σ≡Prop (Raw.edge-prop s) (last-readback s t)
    F.Relabelling.long-natural (cap-relabelling s) t = Σ≡Prop (Raw.edge-prop s) (long-readback s t)

    cap-is-full-subcomplex : (s : S) → cap-presentation s ≡ Raw.presentation s
    cap-is-full-subcomplex s = F.presentation-path (cap-relabelling s) (cap-vertices-set s)

    cap-realization-equivalence : (s : S)
      → F.Realization (cap-presentation s) ≃ Raw.Realization s
    cap-realization-equivalence s = F.relabel-realization (cap-relabelling s) (cap-vertices-set s)

    cap-contractions : ((s : S) → isContr (Raw.Realization s))
      → (s : S) → isContr (F.Realization (cap-presentation s))
    cap-contractions disks s = isOfHLevelRespectEquiv 0
      (invEquiv (cap-realization-equivalence s)) (disks s)

    full-cap-chart : ((s : S) → isContr (Raw.Realization s))
      → F.Realization original ≃ Join.join S Equator
    full-cap-chart disks = colored-chart (cap-contractions disks)

    full-cap-chart-pole : (disks : (s : S) → isContr (Raw.Realization s))
      (s : S) (v : Vertex) (h : label v ≡ inl s)
      → full-cap-chart disks .fst (F.realization-vertex v) ≡ Join.inl s
    full-cap-chart-pole disks = colored-chart-pole (cap-contractions disks)
