{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthRimQuotient where

-- For an axis v : S¹⁰ → R, lift v(8ζ) to the second James stage.
-- Its realization times 80 has order dividing three. A right axis
-- which covers nine-torsion in the target gives the matching upper bound.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesReading using (module M)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (powers)
open import ChosenCharts using (C)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemThree.CyclicPower using (module Generated)
import CyclicTests
open import PrimeTransfer using (Reduced)
open import RimProductAxes using (V)
open import RimAxisConstraint using (F; G; p; W)
open import FifthCubicNineLift using (K; H)
import RimSuspendedCorrection
open RimSuspendedCorrection.Degree 18 using (E₄)
import CyclicSecondaryImage
import CyclicPrimaryImage
open IsGroupHom

c = π'-comm 21 {A = S₊∙ 5}
module Primary = Torsion H c 3
private module L = M.InDegree 21
B = π'Gr 21 (S₊∙ 4)
i = M.Q.A→B 21
r = L.realize
Axis = S₊∙ 10 →∙ F
mark : fst K → fst H
mark y = pos 80 ℤ[ H ]· fst r y

record Spanning : Type₀ where
  field
    value : fst H
    small : Period 3 H value
    span : (x : fst H) → Period 9 H x → T.∥ Σ[ k ∈ ℕ ] pos k ℤ[ H ]· value ≡ x ∥₁

module Given
  (δ : GroupHom K G)
  (exact : (x : fst K) → isInKer δ x → isInIm i x)
  (next : (z : fst G) → isInKer p z → isInIm δ z)
  (forty : (x : fst B) → Period 40 H (fst E₄ x))
  (correct : (v : Axis) (z : fst V) →
    T.∥ Σ[ u ∈ fst K ] (fst δ u ≡ pos 24 ℤ[ G ]· fst (π'∘∙Hom 20 v) z)
      × isInIm E₄ (pos 2 ℤ[ H ]· fst r u) ∥₁)
  (eight : (v : S₊∙ 10 →∙ S₊∙ 4) (z : fst V) → Period 8 W (fst (π'∘∙Hom 20 v) z))
  (e : GroupEquiv (C 504) V) where
  ζ = Chart.generator 503 V e
  abstract
    adjust : (u : fst K) → isInIm E₄ (pos 2 ℤ[ H ]· fst r u) → Period 80 H (fst r u)
    adjust u hit = multiply H (fst r u) 40 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (pos 40 ℤ[ H ]·_) (sym t) ∙ forty v }) hit

    zero : (u : fst K) → isInKer δ u → Period 80 H (fst r u)
    zero u t = adjust u (T.map (λ { (x , q) → pos 2 ℤ[ B ]· x , homPresℤ· E₄ x (pos 2)
      ∙ cong (pos 2 ℤ[ H ]·_) (sym (L.realize-bottom x) ∙ cong (fst r) q) }) (exact u t))

  module Image = CyclicSecondaryImage.At {V = V} c δ r 80 zero

  module By (v : Axis) where
    b = π'∘∙Hom 20 v
    target = fst b (pos 8 ℤ[ V ]· ζ)

    abstract
      projects : (z : fst V) → Period 8 W (fst p (fst b z))
      projects z = subst (Period 8 W) (same z) (eight ((fst , refl) ∘∙ v) z)
        where
        same : (u : fst V) → fst (π'∘∙Hom 20 ((fst , refl) ∘∙ v)) u ≡ fst p (fst b u)
        same = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂
          (∘∙-assoc (fst , refl) v g)

      choose : isInIm δ target
      choose = next target (cong (fst p) (homPresℤ· b ζ (pos 8))
        ∙ homPresℤ· p (fst b ζ) (pos 8) ∙ projects ζ)

    module At (y : fst K) (q : fst δ y ≡ target) where
      private module Read = Image.Via b 8 ζ y q

      abstract
        period : Period 3 H (mark y)
        period = Read.period 3 (T.map (λ { (u , t , hit) → u , t , adjust u hit }) (correct v ζ))

      covers : ((x : fst H) → Period 9 H x →
        T.∥ Σ[ w ∈ fst K ] (fst r w ≡ x) × isInIm b (fst δ w) ∥₁) → Spanning
      covers decompose = record
        { value = mark y
        ; small = period
        ; span = λ x a → Read.span 503 e refl 9 (inverse 9 640 1 71 refl) x a (decompose x a) }

module Result (proof : Spanning) where
  open Spanning proof

  abstract
    reduced : Reduced 3 H
    reduced x t = T.rec (S.squash₂ _ _) (λ { (n , q) →
      cong (pos 3 ℤ[ H ]·_) (sym q) ∙ powers H value 3 n
      ∙ cong (pos n ℤ[ H ]·_) small ∙ rUnitℤ· H (pos n) })
      (span x (multiply H x 3 3 ∙ t))

    short : (x : fst H) → Period 3 H x → T.∥ Σ[ k ∈ ℕ ] pos k ℤ[ H ]· value ≡ x ∥₁
    short x t = span x (multiply H x 3 3 ∙ cong (pos 3 ℤ[ H ]·_) t ∙ rUnitℤ· H (pos 3))

    chart : (x : fst H) → Period 3 H x → ¬ (x ≡ 1π' 23) → GroupEquiv (C 3) Primary.group
    chart x t nz = CyclicPrimaryImage.Three.chart H c value small
      (λ p → T.rec Empty.isProp⊥ (λ { (n , q) → nz
        (sym q ∙ cong (pos n ℤ[ H ]·_) p ∙ rUnitℤ· H (pos n)) }) (short x t)) short

module Selected (all : T.∥ Spanning ∥₁)
  (x : fst H) (order : Period 3 H x) (live : ¬ (x ≡ 1π' 23)) where
  private
    module A = GroupStr (snd H)
    module B = Generated Primary.group (x , order) 2 (kerGroup≡ Primary.scale order)
    module Test = CyclicTests.Test 2 (1 , tt) (1 , tt)

    abstract
      nz : ¬ isInKer B.hom (1 , tt)
      nz q = live (sym (A.·IdR x) ∙ cong fst q)

  chart : GroupEquiv (C 3) Primary.group
  chart = Test.For.chart tt B.hom nz nz λ n f →
    T.rec T.squash₁ (λ a → Chart.bound 2 _ (Result.chart a x order live) n f) all

  at-one : fst (fst (fst chart) (1 , tt)) ≡ x
  at-one = A.·IdR x

  abstract
    reduced : Reduced 3 H
    reduced y e = T.rec (A.is-set _ _) (λ a → Result.reduced a y e) all
