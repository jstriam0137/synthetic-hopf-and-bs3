{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleTensorReads where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ; isSetℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomEquiv; coHomGr)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite using (finite-mask)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Algebra.SquarefreeSlotIndices as Labels
import HopfInvariantOne.Geometry.EMSquarefreeBarRows as Bar
import HopfInvariantOne.Geometry.EMSquarefreeSlotTable as Table
import HopfInvariantOne.Geometry.EMSquarefreeRowEquality as Kr
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tagged
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Power
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights
import HopfInvariantOne.Geometry.FiniteWeightedCupPowerEntries as Entries
import HopfInvariantOne.Geometry.FiniteWeightedCupPowerRealization as Real
import HopfInvariantOne.Geometry.EMGradedReadDegree as Focus
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

module At (k D : ℕ) where
  module P = Power.At k D
  module H = HopfInvariantOne.Geometry.EMAdmissibleCobarWeights.At k D using (module Fd; module H; classes; data-at-weights)
  module B = Bar.At H.Fd.n using (module In; module B)
  module X = B.In H.H.weights H.classes (H.data-at-weights .snd)
  module R = Real.At P.B.X P.M (finite-mask P.l) P.wt P.rep
  module E = Entries.At P.B.X P.M (finite-mask P.l) P.wt P.rep
  module T = Table.At P.l
  module K = Kr.At P.l
  module I = Labels.At P.l using (to-row; module In)
  module F = R.E.P.R
  actual : ∀ s → T.R.Row s → Mon.At.P.Class (P.B.P.Loops s)
  actual s ms = X.Paint.value (P.B.P.Loops s) ms (B.B.decode s)
  degree : ∀ {s} (ms : T.R.Row s) {Z : Type₀} (f : Z → P.B.EMs s) → X.Paint.value Z ms f .fst ≡ F.total ms
  degree V.[] f = refl
  degree {suc s} (m V.∷ ms) f = PlusBis.+'≡+ (P.wt m) _ ∙ cong (P.wt m +_) (degree ms (λ z i → f z (Cubical.Data.FinData.Base.suc i)))
  represents : (Z : Type₀) {s : ℕ} (ms : T.R.Row s) (f : Z → P.B.EMs s) → R.value Z ms f ≡ X.Paint.value Z ms f
  represents Z V.[] f = refl
  represents Z (m V.∷ ms) f = cong₂ (Mon.At.raw Z)
    (cong (λ x → Tagged.Tag.pull Z (λ z → f z Cubical.Data.FinData.Base.zero) (P.wt m , x)) (P.R.generator m .snd))
    (represents Z ms (λ z i → f z (Cubical.Data.FinData.Base.suc i)))
  module From (prior : P.Previous) where
    module A = P.From prior
    module Re = R.From D A.single using (represents)
    module G = E.From D A.single using (class; selected; missing)
    module On (s t : ℕ) (le : t ≤ D) where
      module Q = I.In H.H.weights t using (module W; index)
      module L = Tagged.Tag (P.B.P.Loops s)
      shift = coHomEquiv {G = ℤ/2} t (equivToIso (P.B.equivalence s))
      cell : F.Row s t → coHomGr t ℤ/2 (P.B.P.Loops s) .fst
      cell r = shift .fst .fst (G.class s t le r)
      realization : (r : F.Row s t) → (t , cell r) ≡ actual s (r .fst)
      realization r = Re.represents s t le r (P.B.P.Loops s) (B.B.decode s) ∙ represents (P.B.P.Loops s) (r .fst) (B.B.decode s)
      module Read (u : Q.W.Index s) where
        r = Iso.fun (Q.index s) u
        γ : AbGroupHom (coHomGr t ℤ/2 (P.B.P.Loops s)) Scalars
        γ = compGroupHom (GroupEquiv→GroupHom (A.chart s t le)) ((λ f → f u) , makeIsGroupHom λ _ _ → refl)
        module Dg = Focus.At (P.B.P.Loops s) Scalars t γ
        private
          project : (w : F.Row s t) → γ .fst (cell w) ≡ Bits.binary .fst .fst (A.All.chart s t le .fst .fst (G.class s t le w) r)
          project w = cong (λ x → Bits.binary .fst .fst (A.All.chart s t le .fst .fst x r)) (retEq (shift .fst) (G.class s t le w))
          same : L.Read.read Scalars Dg.graded (actual s (r .fst)) ≡ true
          same = cong (L.Read.read Scalars Dg.graded) (sym (realization r)) ∙ Dg.matches (cell r) ∙ project r ∙ cong (Bits.binary .fst .fst) (G.selected s t le r)
          other : (ms : T.R.Row s) → ¬ (ms ≡ r .fst) → L.Read.read Scalars Dg.graded (actual s ms) ≡ false
          other ms ne = cases (discreteℕ (F.total ms) t)
            where
            cases : Dec (F.total ms ≡ t) → L.Read.read Scalars Dg.graded (actual s ms) ≡ false
            cases (no diff) = Dg.elsewhere _ (λ p → diff (sym (degree ms (B.B.decode s)) ∙ p)) _
            cases (yes e) = cong (L.Read.read Scalars Dg.graded) (sym (realization (ms , e))) ∙ Dg.matches (cell (ms , e))
              ∙ project (ms , e) ∙ cong (Bits.binary .fst .fst) (G.missing s t le r (ms , e) (λ p → ne (cong fst p)))
        reads : (ms : T.R.Row s) → L.Read.read Scalars Dg.graded (actual s ms) ≡ T.δ ms (u .fst)
        reads ms = cases (T.δ ms (u .fst)) refl
          where
          cases : (b : Bool) → T.δ ms (u .fst) ≡ b → L.Read.read Scalars Dg.graded (actual s ms) ≡ b
          cases true e = cong (λ x → L.Read.read Scalars Dg.graded (actual s x)) (K.sound ms (u .fst) e) ∙ same
          cases false e = other ms λ p → Cubical.Data.Bool.false≢true (sym e ∙ cong (λ x → T.δ x (u .fst)) p ∙ K.same (u .fst))
