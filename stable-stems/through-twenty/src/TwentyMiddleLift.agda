{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyMiddleLift where

-- The Moore lift forces every desuspension of W₂₁ to have
-- order two. Thus any one of them supplies the last coordinate.

import Cubical.HITs.PropositionalTruncation as T
open import ThreeByThree using (send; Period)

private module DetectedPeriod where
  -- Two lifts with the same quotient coordinate have the same n-fold
  -- multiple whenever a second map sends them to n-torsion and reflects
  -- n-torsion on the kernel.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open IsGroupHom

  module Along {K A B D : Group₀} (c : Comm A) (d : Comm D)
    (i : GroupHom K A) (p : GroupHom A B) (s : GroupHom A D)
    (exact : (x : fst A) → isInKer p x → isInIm i x) (n : ℕ)
    (reflect : (u : fst K) → Period n D (fst s (fst i u)) → Period n K u) where
    private
      module X = GroupStr (snd A)
      module V = GroupStr (snd B)
      module Y = GroupStr (snd D)
      module N = Torsion A c n using (scale)
      module U = Torsion D d n using (scale)

      abstract
        kernel : (x : fst A) → isInKer p x → Period n D (fst s x) → Period n A x
        kernel x t r = T.rec (X.is-set _ _) (λ { (v , e) →
          subst (Period n A) e (send {n = n} i v
            (reflect v (subst (Period n D) (sym (cong (fst s) e)) r))) }) (exact x t)

    abstract
      difference : (x y : fst A) → fst p x ≡ fst p y →
        Period n D (fst s x) → Period n D (fst s y) → fst N.scale x ≡ fst N.scale y
      difference x y e t u = GroupTheory.·CancelR A (X.inv (fst N.scale y))
        (cong (fst N.scale x X.·_) (sym (presinv (snd N.scale) y))
          ∙ sym (pres· (snd N.scale) _ _)
          ∙ kernel (x X.· X.inv y) (pres· (snd p) _ _
            ∙ cong₂ V._·_ e (presinv (snd p) y) ∙ V.·InvR _)
            (pres· (snd h) _ _ ∙ cong₂ Y._·_ (t ∙ sym u) (presinv (snd h) y) ∙ Y.·InvR _)
          ∙ sym (X.·InvR _))
        where
        h : GroupHom A D
        h = compGroupHom s U.scale

private module JamesMooreImage where
  -- In the first James range, a Moore extension annihilated by
  -- the Whitehead square gives a Hopf preimage of the same period.

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  import Cubical.HITs.SetTruncation as ST

  private module MooreFibreLift where
    -- A family in the fibre, null after projection, comes from the
    -- boundary. Restriction to a Moore bottom gives a lift killed by p.
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_; ΣPathP)
    open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
    open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
    open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
    open import LowMooreAdjoint using (up; down)
    open import SuspendedCofiber using (module Additivity)
    open import LowMoore using (module Space)
    open ST using (∣_∣₂)

    module Over {X Y : Pointed₀} (f : X →∙ Y) where
      private
        module V = FiberSequence f using (fiber-loop-iso; inclusion)
        β = boundary f
        e : Ω Y ≃∙ fiber∙ V.inclusion
        fst e = isoToEquiv (invIso V.fiber-loop-iso)
        snd e = ΣPathP (snd β , refl)

        over : projection V.inclusion ∘∙ ≃∙map e ≡ β
        over = ΣPathP (refl , sym (rUnit (snd β)))

        abstract
          loop : {D : Pointed₀} (h : D →∙ fiber∙ f) (q : projection f ∘∙ h ≡ const∙ _ _) →
            Σ[ a ∈ (D →∙ Ω Y) ] β ∘∙ a ≡ h
          loop {D} h q = a , cong (_∘∙ a) (sym over) ∙ ∘∙-assoc (projection V.inclusion) (≃∙map e) a
            ∙ cong (projection V.inclusion ∘∙_) (Iso.sec E L.pointed-lift) ∙ L.lift-square
            where
            module L = PointedLift V.inclusion h q
            E : Iso (D →∙ Ω Y) (D →∙ fiber∙ V.inclusion)
            E = pre∘∙equiv e
            a : D →∙ Ω Y
            a = Iso.inv E L.pointed-lift

      module At (n p : ℕ) where
        module M = Space n p using (module Into; M; S; bottom)
        V₀ = π'Gr (suc n) Y
        connect : fst V₀ → fst (π'Gr n (fiber∙ f))
        connect = ST.map (λ x → β ∘∙ down {X = M.S} x)

        private
          abstract
            bottom : (g : M.M →∙ Ω Y) → Period p V₀ ∣ up (g ∘∙ M.bottom) ∣₂
            bottom g = send {n = p} (Additivity.step n Y) ∣ g ∘∙ M.bottom ∣₂
              (M.Into.obstruction (Ω Y) _ T.∣ ∣ g ∣₂ , refl ∣₁)

        abstract
          lift : (h : M.M →∙ fiber∙ f) → ∣ projection f ∘∙ h ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
            T.∥ Σ[ x ∈ fst V₀ ] Period p V₀ x × (connect x ≡ ∣ h ∘∙ M.bottom ∣₂) ∥₁
          lift h null = T.map (λ q → let g , t = loop h q in
            ∣ up (g ∘∙ M.bottom) ∣₂ , bottom g , cong ∣_∣₂
              (cong (β ∘∙_) (Iso.ret ΩSuspAdjointIso (g ∘∙ M.bottom))
                ∙ sym (∘∙-assoc β g M.bottom) ∙ cong (_∘∙ M.bottom) t))
            (Iso.fun ST.PathIdTrunc₀Iso null)

  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn using (S₊∙)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)

  import NineKernel
  import StemSeven.JamesStage as Stage
  import JamesInvariant
  open ST using (∣_∣₂)

  module At (r k p : ℕ)
      (read : 3 + k + 2 ≤ 3 · Stage.At.d r)
      (rim : 2 + k + 2 ≤ Stage.At.t r) where
    module J = JamesInvariant.James r k read rim
      using (module M; H; V; Y; read-equiv; rim-equiv; value; δ)
    module M = J.M
    module K = NineKernel.James r using (module Degree; module W)
    module F = MooreFibreLift.Over.At M.bottom (suc k) p using (module M; connect; lift)

    private
      j = projection M.bottom
      w = K.W.w
      a = idfun∙ (S₊∙ M.s)
      abstract
        square : ∣ j ∘∙ M.rim ∣₂ ≡ ∣ w ∣₂
        square = cong ∣_∣₂ (sym (∘∙-idˡ (j ∘∙ M.rim)) ∙ ∘∙-assoc j M.rim a)
          ∙ K.Degree.agrees (r + suc r) ∣ a ∣₂ ∙ cong ∣_∣₂ (∘∙-idˡ w)

        boundary : (x : fst J.V) → fst J.δ x ≡ F.connect x
        boundary = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    abstract
      lift : (b : F.M.M →∙ S₊∙ M.s) → ∣ w ∘∙ b ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
        T.∥ Σ[ x ∈ fst J.Y ] Period p J.Y x × (fst J.H x ≡ ∣ b ∘∙ F.M.bottom ∣₂) ∥₁
      lift b z = T.map (λ { (v , t , e) → fst (fst J.read-equiv) v ,
        send {n = p} (GroupEquiv→GroupHom J.read-equiv) v t ,
        sym (retEq (fst J.rim-equiv) _) ∙ cong (invEq (fst J.rim-equiv))
          (J.value v ∙ boundary v ∙ e ∙ cong ∣_∣₂ (∘∙-assoc M.rim b F.M.bottom))
          ∙ retEq (fst J.rim-equiv) _ })
        (F.lift (M.rim ∘∙ b) (sym (cong ∣_∣₂ (∘∙-assoc j M.rim b))
          ∙ cong (ST.map (_∘∙ b)) square ∙ z))

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum as Sum using ()
import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
open import ChosenCharts using (C; _⊕_)
open import StableStems.ClassicalLow using (first; first-at-one)
open import TwentyUpperParity
open import TwentyUpperIntegral using (module With; middle)
open import TwentyRimLift using (g)
import TwentyNineteenMono

import TwentyWhiteheadMoore

import ExactCyclicLift
open IsGroupHom

up = compGroupHom E₂₀ E₂₁
Lifted = Σ[ y ∈ fst A₂₀ ] Period 2 A₂₀ y × (fst H₂₀ y ≡ High.one)

abstract
  lifted : T.∥ Lifted ∥₁
  lifted = T.rec T.squash₁ (λ { (b , t , z) → T.map
    (λ { (y , p , q) → y , p , q ∙ t ∙ sym (first-at-one 34) })
    (JamesMooreImage.At.lift 17 36 2 (16 , refl) (15 , refl) b z) }) TwentyWhiteheadMoore.exists

  reflect : (x : fst A₁₉) → Period 2 Stable (fst stable x) → Period 2 A₁₉ x
  reflect x t = Read.low _ (homPresℤ· stable x (pos 2) ∙ t)
    (homPresℤ· H₁₉ x (pos 2) ∙ Low.C.period _)

  read : (x : fst A₂₀) → fst E₂₀ x ≡ w → fst H₂₀ x ≡ High.one
  read x e = Sum.rec (λ z → Empty.rec (top x e z)) (λ t → t) (High.cases (fst H₂₀ x))

private
  comm = π'-comm 38 {A = S₊∙ 20}
  module D = DetectedPeriod.Along comm (π'-comm 40 {A = S₊∙ 22})
    E₁₉ H₂₀ up Nineteen.exact 2 reflect using (difference)
  module K = ExactCyclicLift.Image E₁₉ H₂₀ TwentyNineteenMono.injective Nineteen.suspends Nineteen.exact
    using (module Split)

abstract
  order : (x : fst A₂₀) → fst E₂₀ x ≡ w → Period 2 A₂₀ x
  order x h = T.rec (GroupStr.is-set (snd A₂₀) _ _)
    (λ { (y , p , q) → D.difference x y (read x h ∙ sym q)
        (subst (Period 2 Stable) (sym (cong (fst E₂₁) h ∙ Critical.square-suspends-to-zero))
          (rUnitℤ· Stable (pos 2))) (send {n = 2} up y p) ∙ p }) lifted

Model = (C 2 ⊕ C 24) ⊕ C 2

module Coordinates (x : fst A₂₀) (h : fst E₂₀ x ≡ w) where
  module S = K.Split comm 0 (first 34) x (order x h) (read x h) using (chart; first; last)

  module StableChart (e : GroupEquiv (C 24) Stable) where
    module V = With e

    chart : GroupEquiv Model A₂₀
    chart = compGroupEquiv (GroupEquivDirProd V.lower-chart idGroupEquiv) S.chart

    abstract
      suspends : (i : fst (C 2 ⊕ C 24)) →
        fst (fst chart) (i , fzero) ≡ fst E₁₉ (fst (fst V.lower-chart) i)
      suspends i = S.first (fst (fst V.lower-chart) i)

      first-axis : fst (fst chart) ((fone , fzero) , fzero) ≡ g
      first-axis = suspends (fone , fzero) ∙ cong (fst E₁₉) V.lower-axis ∙ middle

      last : fst (fst chart) ((fzero , fzero) , fone) ≡ x
      last = cong (λ z → fst (fst S.chart) (z , fone)) (pres1 (snd V.lower-chart)) ∙ S.last
