{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FullRelativeLayerEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-<suc; ¬-<-zero)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupHom≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.EMHomotopySupport as Support
import HopfInvariantOne.Geometry.SteenrodIndecomposableDual as Squares
import HopfInvariantOne.Geometry.EvaluationOperations as Ev
import HopfInvariantOne.Geometry.RelativeOperationDual as Relative
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Page
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages

module Forms (X : Pointed₀) (N : ℕ) where
  Dual = HomAbGroup (coHomRedGr N ℤ/2 X) ℤ/2
  Tests = Σ[ d ∈ ℕ ] Σ[ ne ∈ (¬ (d ≡ N)) ] Σ[ op ∈ (EM∙ ℤ/2 d →∙ EM∙ ℤ/2 N) ] coHomRed d ℤ/2 X
  tests : AbGroupHom Dual (ΠAbGroup {X = Tests} λ _ → ℤ/2)
  tests .fst v (d , ne , op , u) = v .fst (ST.map (op ∘∙_) u)
  tests .snd = makeIsGroupHom λ _ _ → refl
  G = Group→AbGroup (kerGroup tests) (λ u v → kerGroup≡ tests (AbGroupStr.+Comm (Dual .snd) (u .fst) (v .fst)))
  module S = Squares.At X N using (G; equal)
  equal : (f g : G .fst) → ((u : coHomRed N ℤ/2 X) → f .fst .fst u ≡ g .fst .fst u) → f ≡ g
  equal f g p = kerGroup≡ tests (GroupHom≡ (funExt p))
  private
    off : (d i : ℕ) → d + suc i ≡ N → ¬ (d ≡ N)
    off d i p same = ¬-<-zero (subst (0 <_) (inj-m+ {m = d} (p ∙ sym same ∙ sym (+-zero d))) zero-<suc)
    agrees : (d i : ℕ) (p : d + suc i ≡ N) (x : coHomRed d ℤ/2 X) →
      reduced-degree-map p (SqRed⁺ d (suc i) x) ≡ ST.map ((Support.Support.degree-map ℤ/2 p ∘∙ Sq⁺∙ d (suc i)) ∘∙_) x
    agrees d i p = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ x → cong ST.∣_∣₂ (sym (∘∙-assoc (Support.Support.degree-map ℤ/2 p) (Sq⁺∙ d (suc i)) x)))
  restrict : AbGroupHom G S.G
  restrict .fst f .fst = f .fst
  restrict .fst f .snd = funExt λ { (d , i , p , x) → cong (f .fst .fst) (agrees d i p x)
    ∙ funExt⁻ (f .snd) (d , off d i p , (Support.Support.degree-map ℤ/2 p ∘∙ Sq⁺∙ d (suc i)) , x) }
  restrict .snd = makeIsGroupHom λ f g → S.equal
    (restrict .fst (AbGroupStr._+_ (G .snd) f g))
    (AbGroupStr._+_ (S.G .snd) (restrict .fst f) (restrict .fst g)) (λ _ → refl)

module Layer {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n : ℕ) where
  private module R = Relative.At obs n using (Q; π; module D; module G; evaluating; relative; equivalence; computes; coordinates)
  open R public using (Q; π)
  Coverage = R.G.Complete
  module F = Forms R.Q (3 + n) using (G; equal; restrict)
  private module E = Ev.Evaluation (suc n) {X = R.Q} using (different-degree-operation-zero)
  evaluate : AbGroupHom R.π F.G
  evaluate .fst x .fst = R.evaluating .fst x .fst
  evaluate .fst x .snd = funExt λ { (d , ne , op , u) → E.different-degree-operation-zero d ne op u (R.relative .fst x) }
  evaluate .snd = makeIsGroupHom λ x y → F.equal
    (evaluate .fst (AbGroupStr._+_ (R.π .snd) x y))
    (AbGroupStr._+_ (F.G .snd) (evaluate .fst x) (evaluate .fst y)) λ u →
    cong (λ z → z .fst .fst u) (IsGroupHom.pres· (R.evaluating .snd) x y)
  computed : (x : R.π .fst) → F.restrict .fst (evaluate .fst x) ≡ R.evaluating .fst x
  computed x = R.D.equal (F.restrict .fst (evaluate .fst x)) (R.evaluating .fst x) λ _ → refl
  module Complete (coverage : R.G.Complete) where
    private
      e = R.equivalence coverage .fst
      back : F.G .fst → R.π .fst
      back v = invEq e (F.restrict .fst v)
    abstract
      chart : AbGroupEquiv R.π F.G
      chart .fst = isoToEquiv (iso (evaluate .fst) back
        (λ v → F.equal (evaluate .fst (back v)) v λ x → cong (λ z → z .fst .fst x) (secEq e (F.restrict .fst v)))
        (λ x → cong (invEq e) (computed x) ∙ retEq e x))
      chart .snd = evaluate .snd
      evaluates : (x : R.π .fst) → chart .fst .fst x ≡ evaluate .fst x
      evaluates x = refl
  reads : (x : R.π .fst) → R.G.values (F.restrict .fst (evaluate .fst x)) ≡ R.coordinates .fst .fst x
  reads x = cong R.G.values (computed x) ∙ R.computes x

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module At {X : Pointed₀} {h : ℕ} (x : T.Layer h X) (n r : ℕ) (ok : r ≤ w) where
    private module P = Page.Window.Single base w room x using (module F; complete)
    module In (degree : 3 + n ≡ P.F.a + r) = Layer.Complete P.F.obs n (P.complete n r ok degree) using (chart)
