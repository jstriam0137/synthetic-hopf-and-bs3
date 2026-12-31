{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaSeven where

-- Normalize both brackets using a single Moore extension.
import KappaMoore

module Lifted where
  -- The corrected Moore-space class. It lies in the kernel of
  -- the chosen η-extension and projects outside the η-image.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
  open import LowProducts using (η; ν)
  open import StableStems.ClassicalLow using (first)
  open import StableSecond using (second-stem)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  open import MarkedSixth using (sixth-stem)
  open import MarkedSeventh using (seventh-stem)
  open import UnstableClient using (eleven-five; twelve-five)
  open import StemSeven.Cyclic120 using (module Chart)
  open import TenthSuspensions using (onto-eight)
  open KappaMoore.Correction using (G; read; top)
  private module Fix = KappaMoore.Correction using (module From; contract; end; v)

  module Outside = KappaMoore.Projection using (module At)
  import EpsilonTriple
  import ConeNineDouble
  import EtaNineAction

  private
    module B = KappaMoore.Orders.From (Chart.period 1 _ (second-stem 6)) (Chart.period 1 _ (first 8))
      (fourth-stem 5) fifth-stem (Chart.period 1 _ (sixth-stem 2)) (seventh-stem 3)
    module A = Outside.At (ν 0) (ν 3) (ν 6) (ν 8)
    module L = A.A.From B.bounds (Chart.period 1 _ eleven-five) (Chart.period 29 _ twelve-five)
      using (candidate; projects)
    module D = A.From (A.A.V.compare 6 (ν 0)) (A.A.W.compare 6 (ν 3))
      (fourth-stem 4) (fifth-stem 4) (Chart.period 1 _ (sixth-stem 3)) EpsilonTriple.detected
      using (outside)
    module F = Fix.From (ConeNineDouble.cases Fix.v) onto-eight EtaNineAction.vanishes EtaNineAction.section
      using (correct)
    result = F.correct (fst L.candidate)

  abstract
    β : fst G
    β = fst result

    null : isInKer read β
    null = fst (snd result)

    outside : ¬ isInIm (π'∘∙Hom 18 (η 8)) (fst top β)
    outside p = D.outside _ L.projects (subst (isInIm (π'∘∙Hom 18 (η 8))) (snd (snd result)) p)

    end-null : T.∥ Fix.end ≡ const∙ _ _ ∥₁
    end-null = Fix.contract (ConeNineDouble.cases Fix.v)

module Bracket where
  -- For a fixed representative β, normalize the right track of
  -- ⟨ν₇, Eα, Eβ⟩ by comparing four times the nullhomotopy with
  -- the given factorization of 4α over the top of the Moore space.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (_≃_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open ST using (∣_∣₂; ∥_∥₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StableStems.Range using (module Stem)
  open import SuspendedClasses using (S; up∙; compose)
  open import ThreeByThree using (Period)
  open KappaMoore.Cell using (M; d; q; α; j)
  open KappaMoore.Correction using (four; end; triangle)
  import NullComponents as N
  import SuspendedExtensionFactor as Extension
  import TodaSelection

  module For (a : S₊∙ 10 →∙ S₊∙ 7)
    (first : isContr (fst (Stem.G 4 1))) (second : isContr (fst (Stem.G 5 0)))
    (high : (u : S₊∙ 12 →∙ S₊∙ 9) (x : fst (Stem.G 8 2)) → isInKer (π'∘∙Hom 19 u) x)
    (low : (u : S₊∙ 13 →∙ S₊∙ 7) (x : fst (Stem.G 8 3)) → isInKer (π'∘∙Hom 20 u) x)
    (off : (x : fst (π'Gr 20 (S₊∙ 10))) → Period 4 (π'Gr 20 (S₊∙ 10)) x →
      isInKer (π'∘∙Hom 20 a) x)
    {r : ℕ} (labels : fst (π'Gr 19 (S₊∙ 9)) ≃ Fin r) (exists : T.∥ N.Null end ∥₁) where
    private
      module E = Extension.At d using (factor)
      left = a ∘∙ up∙ 1 α
      abstract
        left-null : T.∥ N.Null left ∥₁
        left-null = Iso.fun ST.PathIdTrunc₀Iso
          (T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
            ∙ cong (ST.map (_∘∙ up∙ 1 q)) (isContr→isProp second ∣ v ∣₂ (1π' 12))
            ∙ cong ∣_∣₂ (constantPointed≡ (const∙ _ _ ∘∙ up∙ 1 q) refl) })
          (E.factor 0 left (isContr→isProp first _ _)))

    module At (β : S₊∙ 19 →∙ M) (null : ∣ α ∘∙ β ∣₂ ≡ 1π' 19) where
      module A = TodaSelection.Degree.For a α β
      private
        module R = N.Pull.With end (q ∘∙ β) (λ u → high u ∣ up∙ 1 (q ∘∙ β) ∣₂) using (component)
        abstract
          square : four ∘∙ (α ∘∙ β) ≡ end ∘∙ (q ∘∙ β)
          square = sym (∘∙-assoc four α β) ∙ cong (_∘∙ β) triangle ∙ ∘∙-assoc end q β

          origin : ∥ N.Null (four ∘∙ (α ∘∙ β)) ∥₂
          origin = ST.map (square ∙_) (R.component exists)

          vanish : A.P.Left
          vanish u = T.rec (ST.squash₂ _ _) (λ { (v , t) →
            cong (ST.map (_∘∙ up∙ 2 β)) (sym t)
            ∙ cong ∣_∣₂ (∘∙-assoc v (up∙ 2 q) (up∙ 2 β) ∙ cong (v ∘∙_) (sym (compose 2 q β)))
            ∙ low v ∣ up∙ 2 (q ∘∙ β) ∣₂ }) (E.factor 1 u (isContr→isProp second _ _))

        module Select = A.With 2 2 labels (Iso.fun ST.PathIdTrunc₀Iso null) origin off using (choose)

      abstract
        value : A.P.Candidate
        value = Select.choose vanish left-null

-- A specified unstable Toda class. The *map* representing the
-- corrected Moore lift is never extracted from set truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΣSndProp; isSetΠ)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.Data.Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import LowProducts using (η; ν)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open KappaMoore.Cell using (M; α; αj)
open KappaMoore.Correction using (G; read; top)
open import SevenFibreHopf using (H; James)
open import SevenRestriction using (encode) renaming (u to column)
open import SuspensionComposition using (iterate)
import FourteenNuTorsion
import NuEightAction
import SevenMooreHopf as Hopf
open IsGroupHom

A = π'Gr 20 (S₊∙ 7)
module Test = Hopf.Test α

Represents : fst G → fst A → Type₀
Represents x z = T.∥ Σ[ β ∈ (S₊∙ 19 →∙ M) ] (∣ β ∣₂ ≡ x) × Test.B.Member β z ∥₁

private
  labels : fst (π'Gr 19 (S₊∙ 9)) ≃ Fin 1008
  labels = compEquiv (invEquiv (fst (All.twenty-nine complete))) (isoToEquiv (Iso-Fin×Fin-Fin· {2} {504}))

  module Make = Bracket.For (ν 2) (fourth-stem 1) (fifth-stem 0)
    NuEightAction.Nine.vanishes NuEightAction.Seven.vanishes FourteenNuTorsion.seven labels Lifted.end-null
    using (module At)

  abstract
    realize : (x : fst G) → isInKer read x → Σ[ z ∈ fst A ] Represents x z
    realize = ST.elim (λ _ → isSetΠ λ _ → isSetΣSndProp ST.squash₂ (λ _ → T.squash₁))
      λ β p → let z = Make.At.value β p in fst z , T.∣ β , refl , snd z ∣₁

abstract
  κ₇ : fst A
  κ₇ = fst (realize Lifted.β Lifted.null)

  bracket : Represents Lifted.β κ₇
  bracket = snd (realize Lifted.β Lifted.null)

z = fst top Lifted.β
suspension = iterate 18 10 2

private
  e = compEquiv (fst (Stem.step 8 1)) (fst (Stem.step 8 2))

  abstract
    nonzero : fst suspension z ≡ 1π' 21 → Cubical.Data.Empty.⊥
    nonzero p = Lifted.outside T.∣ 1π' 19 ,
      pres1 (snd (π'∘∙Hom 18 (η 8))) ∙ sym (retEq e (1π' 19))
        ∙ cong (invEq e) (pres1 (snd suspension) ∙ sym p) ∙ retEq e z ∣₁

module At (h : James) (p : Hopf.Cup.Agreement encode column h) where
  abstract
    reads : fst (H h 19) κ₇ ≡ fst suspension z
    reads = T.rec (ST.squash₂ _ _) (λ { (β , t , m) → let u = cong (fst suspension) (cong (fst top) t) in
      Test.At.reads β h p (cong ∣_∣₂ αj) (cong (fst read) t ∙ Lifted.null)
        (λ r → nonzero (sym u ∙ r)) κ₇ m ∙ u }) bracket
