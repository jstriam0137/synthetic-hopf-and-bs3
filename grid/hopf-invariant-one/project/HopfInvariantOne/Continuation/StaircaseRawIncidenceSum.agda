{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseRawIncidenceSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
open import HopfInvariantOne.Geometry.StaircaseCellAttachment using (edgeOfSlot)
open import HopfInvariantOne.Geometry.SmashExteriorAllSourceCells using (before)
open import HopfInvariantOne.Geometry.SmashInnerAllSourceCells using (after)
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.StaircaseProjectionChange as Change
import HopfInvariantOne.Geometry.StaircaseIncidenceSum as Sum
import HopfInvariantOne.Geometry.StaircaseIncidence as Edge
import HopfInvariantOne.Geometry.SmashStaircaseProjections as Old
import HopfInvariantOne.Geometry.SmashLatchingBoundary as Missing
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (R : AbGroup ℓ-zero) (d n i j : ℕ) (a : Slot n) where
  private
    s = suc n
    b = before n a
    c = after n a
    module C = Cells.At F G f g
    module O = Old.Construction F G f g
    module W = Wedge.At.On C.O.grid R d s i j
    module V (k : Slot s) = C.Vertex n i j a k
    module S = LES.Suspension R d
    module H = Exact.Functor R (suc d)
    pull : {A B : Pointed₀} → A →∙ B → coHomRed (suc d) R B → coHomRed (suc d) R A
    pull = coHomFun∙ (suc d)
    source = cofib∙ (V.attach b .fst)
    A = coHomRedGr (suc d) R source
    B = coHomRedGr d R W.layer
    module A₀ = AbGroupStr (A .snd)
    raw = O.P.layer-projection s i j
    δ = V.B.boundary b
    cell = V.B.cofiber-map b
    common = δ ∘∙ cell
    action : AbGroupHom B A
    action = compGroupHom S.up (coHomHom∙ (suc d) common)
  projected : (k : Slot s) → source →∙ _
  projected k = (suspFun∙ (raw k .fst) ∘∙ δ) ∘∙ cell
  private
    absent : (k : Slot s) → Edge.Miss s k (edgeOfSlot n a) → projected k ≡ const∙ _ _
    absent k m = cong (λ h → (suspFun∙ (h .fst) ∘∙ δ) ∘∙ cell) (sym (∘∙-idʳ (raw k)))
      ∙ P.absent (Missing.At.Vertex.Missing.null F G f g n i j a k m)
      where
      e = O.selected-equivalence s i j k
      module P = Change.At e (idfun∙ _) (raw k) (V.projection k) (O.layer-square s i j k) δ cell
  module On (z : coHomRed d R W.layer) where
    value = W.values z
    term : Slot s → A .fst
    term k = pull (projected k) (S.up .fst (value k))
    private
      full : Slot s → B .fst
      full k = coHomFun∙ d (raw k) (value k)
      local : (k : Slot s) → action .fst (full k) ≡ term k
      local k = cong (pull common) (sym (S.up-natural (raw k) (value k)))
        ∙ H.compose common (suspFun∙ (raw k .fst)) (S.up .fst (value k))
        ∙ cong (λ h → pull h (S.up .fst (value k))) (sym (∘∙-assoc (suspFun∙ (raw k .fst)) δ cell))
      miss : (k : Slot s) → Edge.Miss s k (edgeOfSlot n a) → action .fst (full k) ≡ A₀.0g
      miss k m = local k ∙ cong (λ h → pull h (S.up .fst (value k))) (absent k m)
        ∙ H.constant source _ (S.up .fst (value k))
    abstract
      computes : pull common (S.up .fst z) ≡ term b A₀.+ term c
      computes = cong (action .fst) (sym (W.layer-sum z)) ∙ Sum.map-sum action s full
        ∙ Sum.Sum.incident A n a (λ k → action .fst (full k)) miss ∙ cong₂ A₀._+_ (local b) (local c)
