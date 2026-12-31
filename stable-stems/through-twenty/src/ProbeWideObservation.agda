{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeWideObservation where

-- The same comparison reads m and z. On the high tail the m-axis
-- contracts. The z-axis reduces to the three middle loops. The
-- restriction identity of the fourth-stage row on these loops
-- requires no extra sphere-tower lifting hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)

private module ProbeTailObservation where
  -- Reading a low comparison in degree 60. The contraction of the
  -- high part is unique. The difference of any two resulting nulls
  -- is the image of the difference of the original comparisons.

  open import Cubical.Foundations.GroupoidLaws using (lUnit; cong-∙; symDistr; assoc; rCancel)
  open import Cubical.HITs.SetTruncation using (∥_∥₂; map)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
  open import MarkedSecondLayer using (K)
  open import ProbeHighResidual using (Tail; connected)

  abstract
    clear : isProp (Tail →∙ K 60)
    clear = isConnected→∙ {A = Tail} {B = K 60} 62 0 connected (hLevelEM ℤ/2 60)

    unique : (g : Tail →∙ K 60) → isProp (g ≡ const∙ _ _)
    unique g = isProp→isSet clear g (const∙ _ _)

  private
    abstract
      cancel : {X A : Type} {x y : A} {z : X} (f : A → X)
        (p q : x ≡ y) (r : f y ≡ z) →
        (cong f p ∙ r) ∙ sym (cong f q ∙ r) ≡ cong f (p ∙ sym q)
      cancel f p q r = cong ((cong f p ∙ r) ∙_) (symDistr (cong f q) r)
        ∙ sym (assoc (cong f p) r (sym r ∙ sym (cong f q)))
        ∙ cong (cong f p ∙_) (assoc r (sym r) (sym (cong f q))
          ∙ cong (_∙ sym (cong f q)) (rCancel r) ∙ sym (lUnit (sym (cong f q))))
        ∙ sym (cong-∙ f p (sym q))

  module From {U W F : Pointed₀} (β : Tail →∙ F) (tail : W →∙ Tail)
    (k : U →∙ F) (to-U : W →∙ U) where
    Comparison = k ∘∙ to-U ≡ β ∘∙ tail

    module Along {E : Pointed₀} (cut : E →∙ F) (g : U →∙ E) (h : cut ∘∙ g ≡ k) where
      along : Comparison → cut ∘∙ (g ∘∙ to-U) ≡ β ∘∙ tail
      along p = sym (∘∙-assoc cut g to-U) ∙ cong (_∘∙ to-U) h ∙ p

    module Read (f : F →∙ K 60) where
      private
        abstract
          end : f ∘∙ (β ∘∙ tail) ≡ const∙ _ _
          end = sym (∘∙-assoc f β tail)
            ∙ cong (_∘∙ tail) (clear (f ∘∙ β) (const∙ _ _)) ∙ constantPointed≡ _ refl

      Null = f ∘∙ (k ∘∙ to-U) ≡ const∙ _ _
      abstract
        observe : Comparison → Null
        observe p = cong (f ∘∙_) p ∙ end

        difference : (p q : Comparison) →
          observe p ∙ sym (observe q) ≡ cong (f ∘∙_) (p ∙ sym q)
        difference p q = cancel (f ∘∙_) p q end

      component : ∥ Comparison ∥₂ → ∥ Null ∥₂
      component = map observe

open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂; rec)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import StableTower using (T₁₂; x₃)
open import ProbeRotationColumns using (value; entry)
open import PointwiseProbeNull using (module P)
open import ProbeWideMark using (W; to-U)
open import ProbeWideTail using (tail)
open import TwentyRelativeDomain using (R)
import TwentyRelativeDomain as Domain
open import LoopFiberBoundary using (proj)
import ProbeRotationColumns
import ProbeWidePath

import ProbeTailRotation
import ProbeRotationLift
import StableTimeline
import TwentyRelativeStage
import TwentyRelativeColumn
import RestrictRow
import FibreSphereKernel
open import Cubical.Foundations.HLevels using (isOfHLevelPlus)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProbeRotationConstraints
import ProbeRotationArrival

module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₃; X₃; o₃)
  module L = ProbeWidePath.Over t
  open L using (β; k; Comparison; Match; Data; path; module Low)
  open Low using (cut; module C)
  open ProbeTailRotation.Over X₃ o₃ public using (b)
  private module A = ProbeTailObservation.From β tail k to-U using (module Along; module Read)
  private module Axis = A.Read (C.m ∘∙ proj Low.low) using (Null; component)
  private
    ready = fst (snd (snd (x₃ t₃)))
    presented = snd (snd (snd (x₃ t₃)))
    module R₀ = TwentyRelativeStage.At false X₃ o₃ ready presented using (module W; Realization)
    module E = TwentyRelativeColumn.E using (L; connected; expression; fundamental; reads)
    module T₁ = R₀.W.R 53 (30 , refl) using (module High; boundary)
    module T₂ = R₀.W.R 55 (28 , refl) using (module High; boundary)
    module T₀ = R₀.W.R 60 (23 , refl) using (module High; boundary)
    module Rot = ProbeRotationColumns.Read C.F.q E.fundamental E.reads
      using (restrict; restrict₁; restrict₂)

    abstract
      cB : isConnected 3 (typ C.B)
      cB = isConnectedSubtr 3 41 (C.connected (fst ready))
      cC : isConnected 3 (typ C.next)
      cC = connected-sigma 3 cB
        (λ x → isConnectedPath 3 (isConnectedSubtr 4 40 E.connected) (fst C.F.q x) (pt E.L))

  null : Match → ∥ Axis.Null ∥₂
  null m = Axis.component (L.component m)

  module At (v : R₀.Realization) where
    z₁ = fst (v (1 , tt))
    z₂ = fst (v (2 , tt))
    z = fst (v (3 , tt))
    private
      module Kernel = FibreSphereKernel.Over.At C.F.q 60 z (E.expression 18 (R 3)) using (module Given)
      module K = Kernel.Given (cong T₀.High.pull (sym (snd (v (3 , tt)))) ∙ T₀.boundary ∣ z ∣₂)
        (RestrictRow.AtLayer.on-sphere Domain.P 41 18 (R 3) tt) using (vanishes)
    abstract
      columns₁ : ∣ z₁ ∘∙ b ∣₂ ≡ SqRed⁺ 52 1 ∣ entry 2 ∣₂
      columns₁ = Rot.restrict₁ z₁
        (cong T₁.High.pull (sym (snd (v (1 , tt)))) ∙ T₁.boundary ∣ z₁ ∣₂)
      columns₂ : ∣ z₂ ∘∙ b ∣₂ ≡ SqRed⁺ 53 2 ∣ entry 3 ∣₂
      columns₂ = Rot.restrict₂ z₂
        (cong T₂.High.pull (sym (snd (v (2 , tt)))) ∙ T₂.boundary ∣ z₂ ∣₂)
      columns : ∣ z ∘∙ b ∣₂ ≡ value
      columns = Rot.restrict z
        (cong T₀.High.pull (sym (snd (v (3 , tt)))) ∙ T₀.boundary ∣ z ∣₂)

    module For (g : P.U⁺ →∙ C.next) (h : cut ∘∙ g ≡ k) where
      private module J = A.Along cut g h using (along)
      module D = ProbeRotationLift.Over.For X₃ o₃ β cB cC z K.vanishes (g ∘∙ to-U) tail
        using (Aux; Compare; Result; agrees; below; exists; read; value)
      module Shift (a : P.U⁺ →∙ ProbeRotationColumns.M) where
        open ProbeRotationArrival.Over.Change X₃ o₃ g a public using (shift; module Preserves)
        open ProbeRotationArrival.Over.Change.For X₃ o₃ g a β cB cC z K.vanishes to-U tail public
          using (module Given)
      open D public using (Result)
      along : Match → Data → D.Compare
      along m d = J.along (path m d)

      selected : Match → ∥ Result ∥₂
      selected m = rec squash₂ (λ p → D.value (J.along p)) (L.component m)

      abstract
        agrees : (m : Match) (d : Data) (u : D.Aux (along m d)) →
          selected m ≡ ∣ D.read (along m d) u ∣₂
        agrees m d u = cong (rec squash₂ (λ p → D.value (J.along p))) (L.agrees m d)
          ∙ D.agrees (along m d) u

      module Given (e₁ : ∣ z₁ ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
                   (e₂ : ∣ z₂ ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
                   (e₃ : ∣ z ∘∙ g ∣₂ ≡ 0ₕ∙ 60) where
        Conditions : Result → Type
        Conditions (u , _) = (SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53) ×
          (SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55) ×
          (coHomFun∙ 60 u value ≡ 0ₕ∙ 60)

        private
          module Step (p : D.Compare) (a : D.Aux p) = ProbeRotationConstraints.At.On
            to-U b g z₁ z₂ z columns₁ columns₂ columns e₁ e₂ e₃
            (fst (D.read p a))
            (D.below p a 53 z₁ (isOfHLevelPlus 6 (hLevelEM ℤ/2 53)))
            (D.below p a 55 z₂ (isOfHLevelPlus 4 (hLevelEM ℤ/2 55)))
            (snd (D.read p a))
        abstract
          all : (p : D.Compare) (a : D.Aux p) → Conditions (D.read p a)
          all p a = Step.first p a , Step.second p a , Step.third p a

          constrained : (m : Match) → T.∥ Σ[ u ∈ Result ] (selected m ≡ ∣ u ∣₂) × Conditions u ∥₁
          constrained m = T.rec T.squash₁ (λ d → T.map
            (λ a → D.read (along m d) a , agrees m d a , all (along m d) a)
            (D.exists (along m d))) L.exists
