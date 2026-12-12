{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SmallProjectiveDesuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.PathProjective as PP
import SyntheticGeometry.BS3.TorusSource as TS
import SyntheticGeometry.BS3.Polar.JoinMaps as J
open import TorusSmallRestriction using (BT)
import ThreeCellLift as Lift
import LoopedSuspensionInjection as Twice

module CP = PP.Projective (typ BT) (pt BT)

circle : typ (Ω BT) ≃ S₊ 1
circle = compEquiv (invEquiv (EM≃ΩEM+1 {G = ℤAbGroup} 1)) (fst TS.Circle.equivalence)

line : CP.HP 1 ≃ S₊ 2
line = compEquiv CP.line-suspension (isoToEquiv (S.congSuspIso (equivToIso circle)))

private
  join₃ = compEquiv (J.map-equiv circle circle) (fst (joinSphereEquiv∙ 1 1))
  join₅ = compEquiv (J.map-equiv join₃ circle) (fst (joinSphereEquiv∙ 3 1))

  module Cell (n : ℕ) {U V : Type₀} (source : CP.Total n ≃ U) (base : CP.HP n ≃ V) where
    attach : U → V
    attach = fst base ∘ CP.projection n ∘ invEq source

    chart : CP.HP (suc n) ≃ P.cofib attach
    chart = compEquiv (CP.Successor.successor n) (compEquiv
      (P.symPushout (CP.projection n) (λ _ → tt))
      (P.pushoutEquiv (λ _ → tt) (CP.projection n) (λ _ → tt) attach
        source (idEquiv Unit) base refl
        (funExt λ s → cong (fst base ∘ CP.projection n) (sym (retEq source s)))))

    inclusion : (z : CP.HP n) → fst chart (CP.inclusion n z) ≡ P.inr (fst base z)
    inclusion z = refl

  module Lower = Cell 1 (compEquiv (CP.total-coordinates 1) join₃) line
  module Upper = Cell 2 (compEquiv (CP.total-coordinates 2) join₅) Lower.chart
  module T = Lift.Cells.Top Lower.attach Upper.attach (Ω (S₊∙ 3)) (Ω (Ω (Ω (S₊∙ 5))))
    Twice.looped-unit Lift.DoubleUnit.connected Lift.DoubleUnit.source-connected
    Lift.DoubleUnit.target-homogeneous Twice.looped-unit-mono

-- The restriction on the projective plane is preserved as an actual homotopy.
desuspend : (f : CP.HP 3 → typ (Ω (Ω (Ω (S₊∙ 5))))) →
  PT.∥ Σ[ h ∈ (CP.HP 3 → typ (Ω (S₊∙ 3))) ]
    ((z : CP.HP 2) → fst Twice.looped-unit (h (CP.inclusion 2 z)) ≡ f (CP.inclusion 2 z)) ∥₁
desuspend f = PT.map restore (T.desuspend (f ∘ invEq Upper.chart))
  where
  restore : _ → _
  restore (h , agrees) = h ∘ fst Upper.chart , λ z →
    cong (fst Twice.looped-unit ∘ h) (Upper.inclusion z)
    ∙ agrees (fst Lower.chart z)
    ∙ cong f (cong (invEq Upper.chart) (sym (Upper.inclusion z))
      ∙ retEq Upper.chart (CP.inclusion 2 z))
