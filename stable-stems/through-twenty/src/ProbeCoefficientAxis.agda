{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeCoefficientAxis where

-- Include the fibre of reduction in the relative stage, over the
-- constant X coordinate. The strict formula retains the homotopy
-- used by naturality of the cohomology boundary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

private module OrientedReductionFibre where
  -- The fibre of mod-two reduction carries a specified equivalence
  -- with the integral Eilenberg–Mac Lane space. The coefficient map
  -- comparison is a proposition since its pointed function space is a set.
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomRed; coHomFun∙)
  open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1∙; isConnectedKn)
  open import LoopFiberBoundary using (proj; sequence)
  open import IntegralReductionFibre using (same)
  open import HopfInvariantOne.Serre.FiberEquivalences using (pre-equivalence; transport-equivalence)
  import Cubical.Data.Empty
  import IntegralReductionFibre
  import StableReductionChart
  import MarkedFirstLetter
  open ST using (∣_∣₂)

  module At (k : ℕ) where
    module A = IntegralReductionFibre.At k using (module H; module I; e; j; reads; β)
    module I = A.I using (K; Z; i; reads; s)
    open I using (s; Z; i; K)
    F = fiber∙ s
    d = 2 + k

    private
      abstract
        below : isProp (Z →∙ K (suc k))
        below u v = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc k)) (funExt λ x →
          cong (Tr.rec (hLevelEM ℤ/2 (suc k)) (fst u))
            (isContr→isProp (isConnectedKn (suc k)) Tr.∣ x ∣ₕ Tr.∣ pt Z ∣ₕ)
          ∙ snd u ∙ sym (snd v)
          ∙ cong (Tr.rec (hLevelEM ℤ/2 (suc k)) (fst v))
            (isContr→isProp (isConnectedKn (suc k)) Tr.∣ pt Z ∣ₕ Tr.∣ x ∣ₕ))

        coefficient : A.j ≡ s
        coefficient = T.rec (isOfHLevel→∙EM (suc k) 0 below _ _) (λ t → t) A.reads

    abstract
      fibre : Z ≡ F
      fibre = Kn≃ΩKn+1∙ ∙ same (fst (sequence A.β))
        ∙ sym (same (pre-equivalence (proj A.β) A.e)) ∙ cong fiber∙ coefficient

      oriented : Z ≃∙ F
      oriented = transport-equivalence fibre

    α : Z →∙ F
    α = ≃∙map oriented

    private
      abstract
        extends : (f g : Z →∙ K d) → f ∘∙ i ≡ g ∘∙ i → f ≡ g
        extends f g e = →∙Homogeneous≡ (isHomogeneousEM d) (funExt (Tr.elim
          (λ x → isOfHLevelPath (2 + d) (hLevelEM ℤ/2 d) _ _) (λ x j → fst (e j) x)))

        unit : (f : Z →∙ K d) → ¬ (∣ f ∣₂ ≡ 0ₕ∙ d) → ∣ f ∣₂ ≡ ∣ s ∣₂
        unit f ne = T.rec (ST.squash₂ _ _) (λ u → cong ∣_∣₂ (extends f s u))
          (Iso.fun ST.PathIdTrunc₀Iso (MarkedFirstLetter.One.detects k _ _
            (λ p → T.rec Cubical.Data.Empty.isProp⊥ (λ v → ne
              (cong ∣_∣₂ (extends f (const∙ _ _) (v ∙ sym (constantPointed≡ _ refl)))))
              (Iso.fun ST.PathIdTrunc₀Iso p))
            (λ p → A.H.fundamental-nonzero (sym I.reads ∙ p))))

        same-unit : (x : coHomRed d ℤ/2 Z) → ¬ (x ≡ 0ₕ∙ d) → x ≡ ∣ s ∣₂
        same-unit = ST.elim (λ _ → isSetΠ λ _ → ST.isSetPathImplicit) unit

    abstract
      reads : (x : coHomRed d ℤ/2 F) → ¬ (x ≡ 0ₕ∙ d) → coHomFun∙ d α x ≡ ∣ s ∣₂
      reads x ne = same-unit (coHomFun∙ d α x)
        (λ p → ne (StableReductionChart.Equiv.mono d oriented x p))

open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; lUnitₖ)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMProduct; Observations; evaluation)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (P; K; coordinates; module On; module I)

module V = OrientedReductionFibre.At 61
L = EMProduct (coordinates P)
axis : Observations (K 63) (coordinates P)
axis (5 , _) = idfun∙ (K 63)
axis _ = const∙ _ _

entry : K 63 →∙ L
entry = evaluation {L = coordinates P} axis

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  module C = On false X o
  q = C.F.q
  b : I.Z →∙ C.B
  b = (λ z → pt X , z) , refl
  F : typ X → Type
  F x = Σ[ z ∈ typ I.Z ] fst q (x , z) ≡ pt L
  base : F (pt X)
  base = pt I.Z , snd q
  raw : F (pt X) → typ C.next
  raw v = (pt X , fst v) , snd v

  private
    compare : (i : Fin 10) → C.adjusted i ∘∙ b ≡ axis i ∘∙ I.s
    compare (0 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (0 , tt)))
    compare (1 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (1 , tt)))
    compare (2 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (2 , tt)))
    compare (3 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (3 , tt)))
    compare (4 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (4 , tt)))
    compare (5 , _) = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
      (funExt λ z → cong (λ u → _+ₖ_ {G = ℤ/2} {n = 63} u (fst I.s z)) (snd C.third) ∙ lUnitₖ {G = ℤ/2} 63 (fst I.s z))
    compare (6 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (6 , tt)))
    compare (7 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (7 , tt)))
    compare (8 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (8 , tt)))
    compare (9 , _) = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ _ → snd (C.adjusted (9 , tt)))

    square : q ∘∙ b ≡ entry ∘∙ I.s
    square i .fst x j = fst (compare j i) x
    square i .snd k j = snd (compare j i) k

  α : (x : typ I.Z) → fst q (fst b x) ≡ fst entry (fst I.s x)
  α x i = fst (square i) x

  private
    path = cong (fst entry) (snd I.s) ∙ snd entry
    adjust : α (pt I.Z) ∙ path ≡ snd q
    adjust = cong fst (compPath-unique (α (pt I.Z)) path refl
      (_ , compPath-filler' (α (pt I.Z)) path)
      (_ , λ i → snd (square (~ i)))) ∙ sym (lUnit (snd q))

  insert : V.F →∙ (F (pt X) , base)
  insert .fst z = fst z , α (fst z) ∙ (cong (fst entry) (snd z) ∙ snd entry)
  insert .snd = λ i → pt I.Z , adjust i

  φ : V.F →∙ C.next
  φ = (raw , refl) ∘∙ insert

  axis-at : I.Z →∙ (F (pt X) , base)
  axis-at = insert ∘∙ V.α

  integral : I.Z →∙ C.next
  integral = (raw , refl) ∘∙ axis-at
