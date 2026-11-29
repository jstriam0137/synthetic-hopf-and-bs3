{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CapFlagCarriers where

-- Literal axial/diagonal priority labels on the signed flag presentation.
-- Every chamber has one common three-ray carrier, computed from that chamber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt; tt*)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapLabels as C
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as Flags
import SyntheticGeometry.BS3.Octahedral.AxisColor as AX
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DG
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision using (Counted)
import SyntheticGeometry.BS3.Physical.ChamberIncidence as Incidence
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Cones
open import SyntheticGeometry.BS3.Physical.FlagRanks
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

Priority : {ℓ : Level} {N A D : Type ℓ} → C.cap_label A → C.cap_label D → N → Labels N A D
Priority (inl a) dg n = inr (inl a)
Priority (inr _) (inl d) n = inr (inr d)
Priority (inr _) (inr _) n = inl n

module Triangle {ℓ : Level} (I : Type ℓ) (L : I → Type ℓ) (Side N : Type ℓ)
  (discrete : Discrete I) (finite : Counted I) (inhabited : PT.∥ I ∥₁)
  (finite-other : (m : I) → Counted (S.OtherAxis I m))
  (inhabited-other : (m : I) → PT.∥ S.OtherAxis I m ∥₁)
  (decide : Discrete Side) (side : (j : I) → L j → Side) (i : I)
  (normal : S.Incidence.Vertex I L → N) where
  module Flag = Flags.Signed I L using (presentation; Triangles; Edges; source; target)
  module Axis = AX.Coloring I L discrete i using (color; corner-face; edge-face; edge-compatible)
  module Diagonal = DG.Coloring I L Side finite inhabited finite-other inhabited-other decide side
    using (color; edge-compatible)

  which-axis : Flag.Triangles → L i
  which-axis ((f , m) , j) = f i
  which-diagonal : Flag.Triangles → Side
  which-diagonal ((f , m) , j) = side (fst j) (f (fst j))
  which-normal : Flag.Triangles → N
  which-normal t = normal (rank-vertex Flag.presentation t middle)

  axial-compatible : (t : Flag.Triangles) (r : Rank)
    → C.compatible (Axis.color (rank-vertex Flag.presentation t r)) (inl (which-axis t))
  axial-compatible ((f , m) , j) corner = Axis.corner-face (fst j) f
  axial-compatible ((f , m) , j) middle = Axis.edge-face m f
  axial-compatible t face = refl

  diagonal-compatible : (t : Flag.Triangles) (r : Rank)
    → C.compatible (inl (which-diagonal t)) (Diagonal.color (rank-vertex Flag.presentation t r))
  diagonal-compatible t corner = refl
  diagonal-compatible t middle = Diagonal.edge-compatible (F.Presentation.first Flag.presentation t)
  diagonal-compatible t face = Diagonal.edge-compatible (F.Presentation.long Flag.presentation t)

  mixed-middle : (t : Flag.Triangles) (r : Rank)
    → Axis.color (rank-vertex Flag.presentation t r) ≡ inr tt
    → Diagonal.color (rank-vertex Flag.presentation t r) ≡ inr tt
    → normal (rank-vertex Flag.presentation t r) ≡ which-normal t
  mixed-middle t corner ax dg = Empty.rec (Sum.⊎Path.inl≢inr _ _ dg)
  mixed-middle t middle ax dg = refl
  mixed-middle t face ax dg = Empty.rec (Sum.⊎Path.inl≢inr _ _ ax)

  private
    axial diagonal : C.cap_label (L i) → C.cap_label Side → N → Labels N (L i) Side
    axial (inl s) dg n = inr (inl s)
    axial (inr _) (inl d) n = inr (inr d)
    axial (inr _) (inr _) n = inl n
    diagonal ax (inl d) n = inr (inr d)
    diagonal (inl s) (inr _) n = inr (inl s)
    diagonal (inr _) (inr _) n = inl n

  axial-first diagonal-first : S.Incidence.Vertex I L → Labels N (L i) Side
  axial-first v = axial (Axis.color v) (Diagonal.color v) (normal v)
  diagonal-first v = diagonal (Axis.color v) (Diagonal.color v) (normal v)

  priority : C.cap_label (L i) → C.cap_label Side → N → Labels N (L i) Side
  priority = axial

  priority-compare : (ax : C.cap_label (L i)) (dg : C.cap_label Side) (n : N)
    → priority ax dg n ≡ Priority ax dg n
  priority-compare (inl a) dg n = refl
  priority-compare (inr _) (inl d) n = refl
  priority-compare (inr _) (inr _) n = refl

  private
    allows-axis : (s : L i) (ax : C.cap_label (L i)) (dg : C.cap_label Side) (n : N)
      → C.fits (inl s) ax → Cones.Coordinates.Allowed (inl s) (axial ax dg n)
    allows-axis s (inl a) dg n h = sym (C.same-side s a h)
    allows-axis s (inr tt) (inl d) n h = tt*
    allows-axis s (inr tt) (inr tt) n h = tt*
    allows-diagonal : (s : Side) (ax : C.cap_label (L i)) (dg : C.cap_label Side) (n : N)
      → C.fits (inl s) dg → Cones.Coordinates.Allowed (inr s) (axial ax dg n)
    allows-diagonal s (inl a) dg n h = tt*
    allows-diagonal s (inr tt) (inl d) n h = sym (C.same-side s d h)
    allows-diagonal s (inr tt) (inr tt) n h = tt*

  axial-permitted : (s : L i) (v : S.Incidence.Vertex I L)
    → C.fits (inl s) (Axis.color v) → Cones.Coordinates.Allowed (inl s) (axial-first v)
  axial-permitted s v = allows-axis s (Axis.color v) (Diagonal.color v) (normal v)
  diagonal-permitted : (s : Side) (v : S.Incidence.Vertex I L)
    → C.fits (inl s) (Diagonal.color v) → Cones.Coordinates.Allowed (inr s) (axial-first v)
  diagonal-permitted s v = allows-diagonal s (Axis.color v) (Diagonal.color v) (normal v)

  axial-apex : (t : Flag.Triangles)
    → Axis.color (rank-vertex Flag.presentation t face) ≡ inl (which-axis t)
  axial-apex t = refl
  diagonal-apex : (t : Flag.Triangles)
    → Diagonal.color (rank-vertex Flag.presentation t corner) ≡ inl (which-diagonal t)
  diagonal-apex t = refl

  axial-zero : (v : S.Incidence.Vertex I L)
    → Axis.color v ≡ inr tt → Diagonal.color v ≡ inr tt → axial-first v ≡ inl (normal v)
  axial-zero v ax dg = cong₂ (λ a d → axial a d (normal v)) ax dg
  diagonal-zero : (v : S.Incidence.Vertex I L)
    → Axis.color v ≡ inr tt → Diagonal.color v ≡ inr tt → diagonal-first v ≡ inl (normal v)
  diagonal-zero v ax dg = cong₂ (λ a d → diagonal a d (normal v)) ax dg

  private
    bounded : (n n₀ : N) (a : L i) (d : Side)
      (ax : C.cap_label (L i)) (dg : C.cap_label Side)
      → C.compatible ax (inl a) → C.compatible (inl d) dg
      → (ax ≡ inr tt → dg ≡ inr tt → n ≡ n₀)
      → Bound n₀ a d (axial ax dg n) × Bound n₀ a d (diagonal ax dg n)
    bounded n n₀ a d (inl s) (inl t) p q mixed = p , sym q
    bounded n n₀ a d (inl s) (inr tt) p q mixed = p , p
    bounded n n₀ a d (inr tt) (inl t) p q mixed = sym q , sym q
    bounded n n₀ a d (inr tt) (inr tt) p q mixed = mixed refl refl , mixed refl refl

  triangle-labels : (t : Flag.Triangles) (r : Rank)
    → Bound (which-normal t) (which-axis t) (which-diagonal t)
        (axial-first (rank-vertex Flag.presentation t r))
      × Bound (which-normal t) (which-axis t) (which-diagonal t)
        (diagonal-first (rank-vertex Flag.presentation t r))
  triangle-labels t r = bounded (normal (rank-vertex Flag.presentation t r))
    (which-normal t) (which-axis t) (which-diagonal t)
    (Axis.color (rank-vertex Flag.presentation t r))
    (Diagonal.color (rank-vertex Flag.presentation t r))
    (axial-compatible t r) (diagonal-compatible t r) (mixed-middle t r)


  module Edges (signs : (j : I) → PT.∥ L j ∥₁) (set-N : isSet N) (set-axis : isSet (L i)) where
    module Incident = Incidence.Signed I L discrete signs inhabited-other
      using (subedge; endrank; restriction; in-chamber)
    private
      axial-chamber : (t : Flag.Triangles) (s : Incidence.Side)
        → Adjacent (axial-first (Flag.source (Incident.subedge t s)))
            (axial-first (Flag.target (Incident.subedge t s)))
      axial-chamber t s = subst2 Adjacent
        (cong axial-first (Incident.restriction t s true))
        (cong axial-first (Incident.restriction t s false))
        (same-face (which-normal t) (which-axis t) (which-diagonal t) _ _
          (triangle-labels t (Incident.endrank s true) .fst)
          (triangle-labels t (Incident.endrank s false) .fst))
      diagonal-chamber : (t : Flag.Triangles) (s : Incidence.Side)
        → Adjacent (diagonal-first (Flag.source (Incident.subedge t s)))
            (diagonal-first (Flag.target (Incident.subedge t s)))
      diagonal-chamber t s = subst2 Adjacent
        (cong diagonal-first (Incident.restriction t s true))
        (cong diagonal-first (Incident.restriction t s false))
        (same-face (which-normal t) (which-axis t) (which-diagonal t) _ _
          (triangle-labels t (Incident.endrank s true) .snd)
          (triangle-labels t (Incident.endrank s false) .snd))

    axial-adjacent : (e : Flag.Edges) → Adjacent (axial-first (Flag.source e)) (axial-first (Flag.target e))
    axial-adjacent e = PT.rec
      (adjacent-prop set-N set-axis (Discrete→isSet decide) _ _)
      (λ { (t , s , p) → subst (λ e → Adjacent (axial-first (Flag.source e)) (axial-first (Flag.target e)))
        p (axial-chamber t s) }) (Incident.in-chamber e)
    diagonal-adjacent : (e : Flag.Edges) → Adjacent (diagonal-first (Flag.source e)) (diagonal-first (Flag.target e))
    diagonal-adjacent e = PT.rec
      (adjacent-prop set-N set-axis (Discrete→isSet decide) _ _)
      (λ { (t , s , p) → subst (λ e → Adjacent (diagonal-first (Flag.source e)) (diagonal-first (Flag.target e)))
        p (diagonal-chamber t s) }) (Incident.in-chamber e)
