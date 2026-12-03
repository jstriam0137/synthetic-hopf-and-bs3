{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedPulledHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; GroupHom≡)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import Cubical.HITs.SetQuotients as SQ
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Num
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ForwardBarRelativeRepresentative as Rep
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Reader
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FiniteCofiberChartNaturality as Chart
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Geom
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Rel
import HopfInvariantOne.Continuation.ReaderLoopedBarWord as Word
import HopfInvariantOne.Continuation.ReaderLoopedBarPairing as Pair
import HopfInvariantOne.Comparison.Homology as H

-- The induced homology map can be specified by its action on cycles.
-- Only the image of the middle relative-fibre term enters the formula.
module At {X Y : Pointed₀} {A B C A′ B′ C′ : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (f′ : Observations Y A′) (g′ : Observations (Stage.next f′) B′) (j′ : Observations (Stage.next g′) C′)
  (r : ℕ) (x : Stage.next g →∙ (Ω^ r) (Stage.next g′)) (v : Stage.next f →∙ (Ω^ r) (Stage.next f′))
  (square : Ω^→ r (Stage.projection g′) ∘∙ x ≡ v ∘∙ Stage.projection g)
  (range : G.Cutoffs) (s k k′ w : ℕ) (shift : r + suc k ≡ suc k′) (row-shift : r + (3 + k) ≡ 3 + k′)
  (l₀ : w ≤ 4 + k) (l₁ : w ≤ 3 + k) (l₂ : w ≤ 2 + k)
  (h₀ : w ≤ 4 + k′) (h₁ : w ≤ 3 + k′) (h₂ : w ≤ 2 + k′)
  (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    n′ = k′ + t
    module F = Full.Layer f (2 + n) using (Coverage; Q)
    module M = Full.Layer g (suc n) using (Coverage; Q)
    module J′ = Full.Layer j n using (Coverage; Q)
    module A₀ = Full.Layer f′ (2 + n′) using (Coverage; Q)
    module A₁ = Full.Layer g′ (suc n′) using (Coverage; Q)
    module A₂ = Full.Layer j′ n′ using (Coverage; Q)
    module L′ = H.Construction (Rel.At.source f g j n) using (Cycles; Homology; class)
    module R′ = H.Construction (Rel.At.source f′ g′ j′ n′) using (Cycles; Homology; class)
    module P = Word.At (Stage.projection g) (Stage.projection g′) r x v square range (suc s) (3 + k) (3 + k′) w row-shift l₁ h₁ using (module From)
    module Bₜ = Bar.In range t using (B)
    numeric = GroupEquiv→GroupHom (Num.At.numeric (Bₜ.B (suc s)) (Bₜ.B (2 + s)))
    module N = Cobar.In.Cohomology range t s using (target; homology-equivalence)
    module Z = H.Construction N.target using (class; cycle≡)
    module Result = AbGroupStr (BG.CohomologyPositive t s .snd)
    milnor = GroupEquiv→GroupHom (invGroupEquiv N.homology-equivalence)
  module From (a : F.Coverage) (b : M.Coverage) (c : J′.Coverage)
    (a′ : A₀.Coverage) (b′ : A₁.Coverage) (c′ : A₂.Coverage)
    (u : Ext.At.Values range s (4 + k) w l₀ F.Q)
    (z : Ext.At.Values range (2 + s) (2 + k) w l₂ J′.Q)
    (w₀ : Ext.At.Values range s (4 + k′) w h₀ A₀.Q)
    (w₁ : Ext.At.Values range (suc s) (3 + k′) w h₁ A₁.Q)
    (w₂ : Ext.At.Values range (2 + s) (2 + k′) w h₂ A₂.Q) where
    private
      pulled = P.From.values w₁
      module V = Reader.At.From f g j range s k w l₀ l₁ l₂ t ok a b c u pulled z using (First; Second; module Laws)
      module W = Reader.At.From f′ g′ j′ range s k′ w h₀ h₁ h₂ t ok a′ b′ c′ w₀ w₁ w₂ using (First; Second; module Laws)
      module E = Rep.At.From f g j range s k w l₀ l₁ l₂ t ok a b c u pulled z using (module With)
      module E′ = Rep.At.From f′ g′ j′ range s k′ w h₀ h₁ h₂ t ok a′ b′ c′ w₀ w₁ w₂ using (module With)
      module Middle = Pair.Regraded.From g g′ r x v square range (suc s) (suc k) (suc k′) w shift row-shift l₁ h₁ w₁ t ok using (relative; module Covered)
      read-high = Geom.At.From.pull range (suc s) (3 + k′) w h₁ A₁.Q w₁ t ok
      read-relative = Chart.Cell.In.read g′ (suc n′) b′
    module With (i : V.First) (o : V.Second) (i′ : W.First) (o′ : W.Second) where
      private
        module L = E.With i o using (representative; on-class; on-middle)
        module R = E′.With i′ o′ using (representative; on-class; on-middle)
      abstract
        natural : (map : AbGroupHom L′.Homology R′.Homology) (onCycles : L′.Cycles .fst → R′.Cycles .fst)
          (on-class : ∀ z → map .fst (L′.class z) ≡ R′.class (onCycles z))
          (on-middle : ∀ z → Middle.relative (z .fst) ≡ onCycles z .fst) →
          V.Laws.read i o ≡ compGroupHom map (W.Laws.read i′ o′)
        natural map onCycles on-class on-middle = GroupHom≡ (funExt (SQ.elimProp (λ _ → Result.is-set _ _)
          (λ z → L.on-class z ∙ cong (λ c → milnor .fst (Z.class c))
            (Z.cycle≡ (L.on-middle z ∙ cong (numeric .fst) (Middle.Covered.natural b b′ (z .fst)
              ∙ cong (λ y → read-high .fst (read-relative y)) (on-middle z)) ∙ sym (R.on-middle (onCycles z))))
            ∙ sym (R.on-class (onCycles z)) ∙ cong ((W.Laws.read i′ o′) .fst) (sym (on-class z)))))
