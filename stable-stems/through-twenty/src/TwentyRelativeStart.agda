{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeStart where

-- Normalize the fourth-stage observations on one chosen relative
-- lift. The generators of D all come from its projection to the base.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module TwentyRelativeNormalized where
  -- If the restrictions to the test space already come from the base,
  -- normalize every fourth-stage observation to vanish there.

  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

  private module FiberNormalizedChoice where
    -- Normalize a fibre class by a restriction while preserving its
    -- prescribed transgression. It suffices that every class on the
    -- test space comes from the base of the fibre sequence.
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Homotopy.Connected using (isConnected)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomHom∙)
    import StableFiberCohomology as LES
    open IsGroupHom

    module At (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
      (source : isConnected (2 + n) (typ A)) (target : isConnected (3 + n) (typ B)) where
      module X = LES.At n f source target using (module Range; F)
      module Degree (d : ℕ) (bound : suc d ≤ suc n + suc n) where
        module E = X.Range ℤ/2 d bound
        private
          module G = AbGroupStr (snd (coHomRedGr d ℤ/2 X.F))
          module K = AbGroupStr (snd (coHomRedGr (suc d) ℤ/2 B))
          i = E.D.E.restriction

        abstract
          vanishes : (x : coHomRed d ℤ/2 A) → isInKer E.δ (fst i x)
          vanishes x = cong E.High.down (E.D.connecting-restriction-zero x)
            ∙ pres1 (snd (invGroupEquiv E.High.iso))

        module On {D : Pointed₀} (h : D →∙ X.F) where
          private
            r = coHomHom∙ {G = ℤ/2} d h
            module L = AbGroupStr (snd (coHomRedGr d ℤ/2 D))

          abstract
            normalize : isSurjective (compGroupHom i r) → (x : coHomRed d ℤ/2 X.F) →
              T.∥ Σ[ y ∈ coHomRed d ℤ/2 X.F ] (fst E.δ y ≡ fst E.δ x) × isInKer r y ∥₁
            normalize onto x = T.map (λ { (v , e) → (x G.+ fst i v) ,
              (pres· (snd E.δ) _ _ ∙ cong (fst E.δ x K.+_) (vanishes v) ∙ K.+IdR _) ,
              pres· (snd r) _ _ ∙ cong (fst r x L.+_) e ∙ L.+InvR _ })
              (onto (L.- fst r x))

  open import Cubical.Foundations.HLevels using (isSetΠ)
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-+ˡ; ≤-trans)
  open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
  open import SteenrodChains using (shift)
  open import AdamsStage using (Spots; module State; module Tests)
  open import AdamsTerms using (H)
  open import StableProfiles using (P2; P3; R3)
  open import TwentyRelativeDomain
  open import TwentyRelativeEvaluation using (module L; module J; module With)
  import AdamsContraction as Chain
  open ST using (∣_∣₂)

  open import Cubical.Data.Sigma using (_×_)
  import TwentyRelativeStage as Stage
  open Stage using (module M)

  private high = Tests.high Q 22 tt

  module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32) where
    module A = Stage.At l X o ready presented using (δ; Choice; boundary; Realization; exists; comparison)
    module C = On l X o using (module F; B; connected; next; projection)
    module V = FiberNormalizedChoice.At 41 C.F.q (isConnectedSubtr 43 1 (C.connected (fst ready))) L.connected
      using (module Degree)
    d : M.Idx → ℕ
    d i = 42 + shift Q (fst i)

    module Test {D : Pointed₀} (h : D →∙ C.next) where
      r : (i : M.Idx) → AbGroupHom (H C.next (d i)) (H D (d i))
      r i = coHomHom∙ (d i) h
      from-base : (i : M.Idx) → AbGroupHom (H C.B (d i)) (H D (d i))
      from-base i = compGroupHom (coHomHom∙ (d i) C.projection) (r i)

      Normal : A.Realization → Type
      Normal v = (i : M.Idx) → isInKer (r i) ∣ fst (v i) ∣₂

      module Covers (full : (i : M.Idx) → isSurjective (from-base i)) where
        private
          Choice : M.Idx → Type
          Choice i = Σ[ a ∈ A.Choice i ] isInKer (r i) ∣ fst a ∣₂

          abstract
            adjust : (i : M.Idx) → A.Choice i → T.∥ Choice i ∥₁
            adjust i (g , p) = T.rec T.squash₁ (λ { (v , t , k) → ST.elim
              {B = λ x → (fst (A.δ (shift Q (fst i)) bound) x ≡ A.boundary i)
                × isInKer (r i) x → T.∥ Choice i ∥₁}
              (λ _ → isSetΠ λ _ → isProp→isSet T.squash₁)
              (λ f e → T.∣ (f , fst e) , snd e ∣₁) v (t ∙ p , k) })
              (Z.normalize (full i) ∣ g ∣₂)
              where
              bound : shift Q (fst i) ≤ 22
              bound = high (fst i) (<ᵗ→< (snd i))
              module Z = V.Degree.On (d i) (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} bound)) (19 , refl)) h

        abstract
          exists : T.∥ Σ[ v ∈ A.Realization ] Normal v ∥₁
          exists = T.rec T.squash₁ (λ w → T.map
            (λ u → (λ i → fst (u i)) , λ i → snd (u i))
            (finite-choice Choice (λ i → adjust i (w i)))) A.exists

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import StableTower using (T₁₂; x₃)
open import ThreeCellNormalized using (D; x; null₄)
open import ThreeCellLines using (module U)
open import HopfWitnesses using (suspended)
open import TwentyRelativeStage using (module M)
import ThreeCellGenerators
import TwentyRelativeInputs
import TwentyRelativeLift

import TwentyFoldRead
import TwentySixthCoordinate
import TwentyMarkedGamma
import StableTimeline
open IsGroupHom using (pres1)

target : D →∙ fiber∙ (Sq⁺∙ 60 4)
target = PointedLift.pointed-lift (Sq⁺∙ 60 4) x null₄

module Over (t : T₁₂) where
  open StableTimeline.Over t using (o₃; X₃; t₃)
  open TwentyMarkedGamma.Over t public using (value; Oriented)
  open TwentyRelativeInputs.Over t false public using (Good; module One)
  open TwentyFoldRead.On false X₃ o₃ public using (module C; read)
  ready = fst (snd (snd (x₃ t₃)))
  presented = snd (snd (snd (x₃ t₃)))
  module A = TwentyRelativeNormalized.Over false X₃ o₃ ready presented
  open A.A public using (Realization)

  module For (b : Oriented) where
    module V = TwentyRelativeLift.Over X₃ o₃ (fst b)
    Projection : (D →∙ C.next) → Type₀
    Projection a = C.projection ∘∙ a ≡ V.f

    module At (a : D →∙ C.next) (p : Projection a) where
      module J = A.Test a
      private
        abstract
          base : coHomFun∙ 60 a (coHomFun∙ 60 C.projection ∣ C.m ∘∙ C.p ∣₂) ≡ ∣ x ∣₂
          base = cong ∣_∣₂ (∘∙-assoc (C.m ∘∙ C.p) C.projection a
            ∙ cong ((C.m ∘∙ C.p) ∘∙_) p ∙ ∘∙-assoc C.m C.p V.f ∙ cong (C.m ∘∙_) V.left)
            ∙ One.base b

        module L = ThreeCellGenerators.With.At suspended C.projection a ∣ C.m ∘∙ C.p ∣₂ base
          using (onto₆₀; onto₆₁; onto₆₃)

        abstract
          full : (i : M.Idx) → isSurjective (J.from-base i)
          full (0 , _) z = T.∣ 0ₕ∙ 46 , pres1 (snd (J.from-base (0 , tt))) ∙ sym (U.small 44 (13 , refl) z) ∣₁
          full (1 , _) z = T.∣ 0ₕ∙ 53 , pres1 (snd (J.from-base (1 , tt))) ∙ sym (U.small 51 (6 , refl) z) ∣₁
          full (2 , _) z = T.∣ 0ₕ∙ 55 , pres1 (snd (J.from-base (2 , tt))) ∙ sym (U.small 53 (4 , refl) z) ∣₁
          full (3 , _) = L.onto₆₀
          full (4 , _) = L.onto₆₁
          full (5 , _) = L.onto₆₃
          full (suc (suc (suc (suc (suc (suc _))))) , ())

      abstract
        exists : T.∥ Σ[ v ∈ Realization ] J.Normal v ∥₁
        exists = J.Covers.exists full

  Fold : (D →∙ C.next) → Type₀
  Fold a = ∣ read ∘∙ a ∣₂ ≡ ∣ target ∣₂

  Fibre : Realization → Oriented → Type₀
  Fibre v b = Σ[ a ∈ (D →∙ C.next) ] For.Projection b a × Fold a × A.Test.Normal a v

  Start : Realization → Type₀
  Start v = Σ[ b ∈ Oriented ] Good b × Fibre v b

  abstract
    realize : (b : Oriented) → Good b → T.∥ Σ[ v ∈ Realization ] Fibre v b ∥₁
    realize b u = T.rec T.squash₁ (λ { (a , p , f) → T.map
      (λ { (v , n) → v , a , p , f , n }) (For.At.exists b a p) }) (One.exists b u)

    exists : T.∥ Σ[ v ∈ Realization ] Start v ∥₁
    exists = T.rec T.squash₁ (λ { (b , u) → T.map (λ { (v , f) → v , b , u , f }) (realize b u) })
      (TwentySixthCoordinate.Over.normalized t)
