{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalIncidence where

-- The cohomological boundary of an arbitrary varying radial coefficient,
-- on a whole family of larger cells. Only the universal simplex
-- connecting homomorphism remains in the incident entry.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; delete)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
import HopfInvariantOne.Geometry.ColoredJoinTotalCochain as Total
import HopfInvariantOne.Geometry.ColoredJoinCochainMissing as M

module At (B : Type₀) (ps : B → Colors) (s d : ℕ) (u : (b : B) → Face (ps b) s)
  (G : AbGroup ℓ-zero)
  (φ : (b : B) → parameter (ps b) s (u b) → typ (Loops s (EM∙ G d)))
  (U : Type₀) (base : U → B) (l : (x : U) → Label (ps (base x)) (suc s)) where
  module Q = Total.At B ps s u (EM∙ G d) φ
  module R = Q.Read U base l
  module D = R.Cell.AtDegree G d
  class : D.Source
  class = ST.∣ Q.total ∣₂
  actual : coHomRed (suc d) G (cofib∙ (R.Cell.local-step .fst))
  actual = coHomFun∙ {A = cofib∙ (R.Cell.local-step .fst)} {B = cofib∙ (R.Cell.upper .fst)} {G = G}
    (suc d) R.Cell.cell-map (D.differential class)

  incident : (i : F.Fin (suc (suc s))) (same : (x : U) → u (base x) ≡ delete (ps (base x)) s i (l x) .fst) →
    actual ≡ D.L.connecting .fst ST.∣ R.Hit.eval i same ∣₂
  incident i same = D.component class ∙ cong (D.L.connecting .fst) (cong ST.∣_∣₂ (R.Hit.reads i same))

  nonincident : (miss : (x : U) → M.Miss (ps (base x)) s (u (base x)) (l x)) → actual ≡ 0ₕ∙ (suc d) {G = G} {A = cofib∙ (R.Cell.local-step .fst)}
  nonincident miss = D.component class
    ∙ cong (D.L.connecting .fst) (cong ST.∣_∣₂ (R.Miss.zero miss))
    ∙ IsGroupHom.pres1 (D.L.connecting .snd)
