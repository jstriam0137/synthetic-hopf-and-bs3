{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SortedRim where

-- The two equator inclusions and their full seam in the actual sorted
-- cap graph.  The seam is derived from the constructor formulas and
-- equivalence naturality, without assuming the graph is a groupoid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.Data.Sum as Sum
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CapCells as C
import SyntheticGeometry.BS3.Physical.InverseSeam as I

module Geometry {ℓ : Level} {S V E : Type ℓ} (l r : E → V) (X D : S → Type ℓ)
  (a b : (s : S) → D s → V ⊎ X s) where
  module Caps = G.FilteredCaps l r X D a b
    using (Equator; CapGraph; cap-equator; filtered-caps; include-cap-graph; sorted-cap-graph;
      module Cap; module Whole; module CapFamily)
  module Chart = C.Chart l r X D a b using (read; read-cap)
  module Inverse = I.LiftSeam Caps.filtered-caps using (seam)

  rim : Caps.Equator → Caps.Whole.Union
  rim = Caps.Whole.embed-equator
  part : (s : S) → Caps.Equator → Caps.Cap.Union s
  part = Caps.Cap.embed-equator
  inside : (s : S) (q : Caps.Equator) → Caps.Cap.forward s (part s q) ≡ Caps.cap-equator s q
  inside = Caps.Cap.equatorial
  included : (s : S) (q : Caps.Equator) → Caps.include-cap-graph s (part s q) ≡ rim q
  included s (G.vertex v) = refl
  included s (G.edge e i) = refl

  outside : (q : Caps.Equator) → Chart.read (rim q) ≡ Caps.CapFamily.equator q
  outside q = cong (invEq Caps.filtered-caps) (Caps.Whole.equatorial q)
    ∙ retEq Caps.filtered-caps (Caps.CapFamily.equator q)

  private
    unit-seam : {Y : Type ℓ} (y : Y)
      → (refl {x = y} ∙ sym (refl ∙ refl)) ∙ refl ≡ refl ∙ refl
    unit-seam y = sym (rUnit _) ∙ sym (lUnit _)
      ∙ cong sym (sym (rUnit refl)) ∙ rUnit refl

    forward-seam : (s : S) (q : Caps.Equator)
      → (cong Caps.Whole.forward (sym (included s q))
          ∙ sym (Caps.sorted-cap-graph s (part s q)))
          ∙ cong (Caps.filtered-caps .fst) (cong (Caps.CapFamily.region s) (inside s q))
        ≡ Caps.Whole.equatorial q ∙ cong (Caps.filtered-caps .fst) (Caps.CapFamily.from-region s q)
    forward-seam s (G.vertex v) = unit-seam _
    forward-seam s (G.edge e i) = unit-seam _

  seam : (s : S) (q : Caps.Equator)
    → (cong Chart.read (sym (included s q)) ∙ Chart.read-cap s (part s q))
        ∙ cong (Caps.CapFamily.region s) (inside s q)
      ≡ outside q ∙ Caps.CapFamily.from-region s q
  seam s q = Inverse.seam (cong Caps.Whole.forward (sym (included s q)))
    (sym (Caps.sorted-cap-graph s (part s q)))
    (cong (Caps.CapFamily.region s) (inside s q))
    (Caps.Whole.equatorial q) (Caps.CapFamily.from-region s q) (forward-seam s q)
