{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteFullDualSecondPage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.IntrinsicAdamsSecondPage as Old
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Finite
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Geometry.CoordinateComplexComparison as Compare
import HopfInvariantOne.Comparison.Homology as H

module Pair {X : Pointed₀} {L M : EMCoordinates} (f : Observations X L) (g : Observations (Stage.next f) M) (n : ℕ) where
  private
    module P = Old.Pair f g n using (module F; module A; module B; chain-square)
    module A = Full.Layer f (suc n) using (Q; π; Coverage; module F; evaluate; module Complete)
    module B = Full.Layer g n using (Q; π; Coverage; module F; evaluate; module Complete)
  module In (a : A.Coverage) (b : B.Coverage) where
    module I = A.Complete a using (chart; evaluates)
    module O = B.Complete b using (chart; evaluates)
    private
      rel = P.F.D.relative-first-differential n
      Δ = P.F.D.H.differential (3 + n)
    differential : AbGroupHom A.F.G B.F.G
    differential = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv I.chart)) (compGroupHom rel (GroupEquiv→GroupHom O.chart))
    chain-square : (x : A.π .fst) → O.chart .fst .fst (rel .fst x) ≡ differential .fst (I.chart .fst .fst x)
    chain-square x = sym (cong (λ v → O.chart .fst .fst (rel .fst v)) (retEq (I.chart .fst) x))
    -- The dual differential on arbitrary full functionals is precomposition
    -- with the actual cohomological boundary in the opposite direction.
    on-class : (z : A.F.G .fst) (u : coHomRed (3 + n) ℤ/2 B.Q) →
      differential .fst z .fst .fst u ≡ z .fst .fst (Δ .fst u)
    on-class z u = cong (λ v → v .fst .fst u) (O.evaluates (rel .fst x))
      ∙ cong (λ v → v .fst .fst u) (P.chain-square x)
      ∙ cong (λ v → v .fst .fst (Δ .fst u)) (sym (I.evaluates x) ∙ secEq (I.chart .fst) z)
      where x = invEq (I.chart .fst) z

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Tower; Layer)
  module Triple {h : ℕ} {X : Pointed₀} (tower : T.Tower (3 + h) X) where
    private
      module A = Finite.Window.Single base w room (tower .fst) using (module F; complete)
      module B = Finite.Window.Single base w room (tower .snd .fst) using (module F; complete)
      module C = Finite.Window.Single base w room (tower .snd .snd .fst) using (module F; complete)
    module At (n r : ℕ) (within : r ≤ w) (degree : 3 + n ≡ C.F.a + r) where
      private
        a = A.complete (2 + n) r within (cong suc (cong suc degree))
        b = B.complete (suc n) r within (cong suc degree)
        c = C.complete n r within degree
        module P = Actual.At A.F.obs B.F.obs C.F.obs n using (source; target; equivalence)
      module Incoming = Pair.In A.F.obs B.F.obs (suc n) a b using (module I; module O; differential; chain-square; on-class)
      module Outgoing = Pair.In B.F.obs C.F.obs n b c using (module I; module O; differential; chain-square; on-class)
      private
        module I = Full.Layer A.F.obs (2 + n) using (module F)
        module M = Full.Layer B.F.obs (suc n) using (module F)
        module O = Full.Layer C.F.obs n using (module F)
        module D = Compare.Conjugate P.target I.F.G M.F.G O.F.G
          Incoming.I.chart Incoming.O.chart Outgoing.O.chart Incoming.differential Outgoing.differential
          Incoming.chain-square Outgoing.chain-square using (target; homology-equivalence)
      full-dual-complex = D.target
      equivalence : AbGroupEquiv (H.Construction.Homology P.source) (H.Construction.Homology full-dual-complex)
      equivalence = compGroupEquiv P.equivalence D.homology-equivalence
