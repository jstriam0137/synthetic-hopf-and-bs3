{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeNormalize where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import AdamsTerms using (H; module At)

private module ProbeFreeLine where
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open ST using (∣_∣₂)
  open IsGroupHom

  -- On the specialized fibre the fourth equation equates the two
  -- remaining low axes. This is the bit that changing slot three removes.
  open import ProbeFreeAxes using (a; b)
  open import ProbeFreeEntry using (row; row₄)
  open import ProbeFreeDomain using (B; L; x; v; z; insert)
  import BinaryJoinedLines

  module On (Y : Pointed₀) (h : Y →∙ L) (zero₄ : coHomFun∙ 55 (insert ∘∙ h) (row 4) ≡ 0ₕ∙ 55) where
    module A = AbGroupStr (snd (H B 55))
    module V = AbGroupStr (snd (H Y 55))
    u = v ∘∙ (insert ∘∙ h)
    m = SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ u ∣₂)
    private
      r = coHomHom∙ {G = ℤ/2} 55 (insert ∘∙ h)
      abstract
        aux : fst r (SqRed⁺ 53 2 ∣ z ∣₂) ≡ V.0g
        aux = SqRed⁺-natural 53 2 (insert ∘∙ h) ∣ z ∣₂
          ∙ cong (SqRed⁺ 53 2) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))
          ∙ pres1 (snd (SqRed⁺Hom {A = Y} 53 2))

        both : fst r b V.+ fst r a ≡ V.0g
        both = sym (pres· (snd r) b a) ∙ sym (V.+IdL _)
          ∙ cong (V._+ fst r (b A.+ a)) (sym aux)
          ∙ sym (pres· (snd r) (SqRed⁺ 53 2 ∣ z ∣₂) (b A.+ a)) ∙ cong (fst r) (sym row₄) ∙ zero₄

    abstract
      right : fst r b ≡ m
      right = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
      left : fst r a ≡ m
      left = sym (BinaryJoinedLines.At.cancel (H Y 55) (At.red-two Y 55) _ _ both) ∙ right

private module ProbeLowCycle where
  -- The two low syzygies, written as equations in cohomology.
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open import SteenrodChains using (_#_)
  open import StableProfiles using (P2; P3; R3)
  open import AdamsStage using (Spots; module State)
  open import TwentyRelativeStage using (module M)
  import TwentyRelativeLow
  import TwentyRelativeStage as Stage
  open IsGroupHom

  private
    module A = At M.L
    module P = AbGroupStr (snd (H M.L 56))
    module Q = AbGroupStr (snd (H M.L 58))

    x y : fst (H M.L 56)
    x = M.term 14 (1 # (2 ∷ 1 ∷ []))
    y = M.term 14 (0 # (10 ∷ []))
    z u w : fst (H M.L 58)
    z = M.term 16 (2 # (3 ∷ []))
    u = M.term 16 (1 # (4 ∷ 1 ∷ []))
    w = M.term 16 (0 # (12 ∷ []))

    abstract
      x′ : x ≡ SqRed⁺ 54 2 (SqRed⁺ 53 1 (M.fundamental 1))
      x′ = A.R.faithful 56 _ _ (M.C.actual 14 (1 # (2 ∷ 1 ∷ [])) refl
        ∙ sym (A.R.word-agrees 53 (2 ∷ 1 ∷ []) (M.fundamental 1)))

      y′ : y ≡ SqRed⁺ 46 10 (M.fundamental 0)
      y′ = A.R.faithful 56 _ _ (M.C.actual 14 (0 # (10 ∷ [])) refl
        ∙ sym (A.R.word-agrees 46 (10 ∷ []) (M.fundamental 0)))

      z′ : z ≡ SqRed⁺ 55 3 (M.fundamental 2)
      z′ = A.R.faithful 58 _ _ (M.C.actual 16 (2 # (3 ∷ [])) refl
        ∙ sym (A.R.word-agrees 55 (3 ∷ []) (M.fundamental 2)))

      u′ : u ≡ SqRed⁺ 54 4 (SqRed⁺ 53 1 (M.fundamental 1))
      u′ = A.R.faithful 58 _ _ (M.C.actual 16 (1 # (4 ∷ 1 ∷ [])) refl
        ∙ sym (A.R.word-agrees 53 (4 ∷ 1 ∷ []) (M.fundamental 1)))

      w′ : w ≡ SqRed⁺ 46 12 (M.fundamental 0)
      w′ = A.R.faithful 58 _ _ (M.C.actual 16 (0 # (12 ∷ [])) refl
        ∙ sym (A.R.word-agrees 46 (12 ∷ []) (M.fundamental 0)))

  module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (v : Stage.At.Realization l X o ready presented) where
    private
      module A₁ = TwentyRelativeLow.Over.Given l X o ready presented v using (first; second; module O)
    open Stage.At.C l X o ready presented using (next)

    module For (Y : Pointed₀) (g : Y →∙ next)
      (low : ∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46) where
      p : fst (H Y 53)
      p = ∣ fst (v (1 , tt)) ∘∙ g ∣₂
      q : fst (H Y 55)
      q = ∣ fst (v (2 , tt)) ∘∙ g ∣₂
      private
        module L = AbGroupStr (snd (H Y 56))
        module J = AbGroupStr (snd (H Y 58))
        a = coHomHom∙ {G = ℤ/2} 56 g
        b = coHomHom∙ {G = ℤ/2} 58 g
        i = compGroupHom (A₁.O.read 14) a
        j = compGroupHom (A₁.O.read 16) b

        abstract
          gap : fst i y ≡ L.0g
          gap = cong (fst i) y′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 56) refl)
            ∙ cong (SqRed⁺ 46 10) low ∙ pres1 (snd (SqRed⁺Hom {A = Y} 46 10))

          gap′ : fst j w ≡ J.0g
          gap′ = cong (fst j) w′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)
            ∙ cong (SqRed⁺ 46 12) low ∙ pres1 (snd (SqRed⁺Hom {A = Y} 46 12))

      abstract
        first : SqRed⁺ 54 2 (SqRed⁺ 53 1 p) ≡ 0ₕ∙ 56
        first = sym (cong (fst i) x′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 56) refl))
          ∙ sym (L.+IdR _) ∙ cong (fst i x L.+_) (sym gap)
          ∙ sym (pres· (snd i) x y) ∙ cong (fst i) (cong (x P.+_) (sym (P.+IdR y)))
          ∙ cong (fst a) A₁.first ∙ pres1 (snd a)

        second : SqRed⁺ 55 3 q J.+ SqRed⁺ 54 4 (SqRed⁺ 53 1 p) ≡ 0ₕ∙ 58
        second = cong₂ J._+_
          (sym (cong (fst j) z′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)))
          (sym (cong (fst j) u′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)))
          ∙ cong (fst j z J.+_) (sym (J.+IdR _) ∙ cong (fst j u J.+_) (sym gap′)
            ∙ sym (pres· (snd j) u w) ∙ cong (fst j) (cong (u Q.+_) (sym (Q.+IdR w))))
          ∙ sym (pres· (snd j) z (u Q.+ (w Q.+ Q.0g))) ∙ cong (fst b) A₁.second ∙ pres1 (snd b)

private module ProbeRotation where
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import SuspendedProjectiveClass using (K)

  private module Incidence where
    open ST using (∣_∣₂)
    open IsGroupHom

    -- Restrict a realization to the adjoint of the suspended slot.
    open import Cubical.HITs.Susp.Base using (Susp∙)
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
    open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
    open import SteenrodChains using (shift)
    open import TwentyRelativeDomain using (P; R)
    import FreeSteenrodLayer
    import LoopIncidenceRows as Rows
    import ProbeRotationRows
    import LoopTrackSum

    module E = FreeSteenrodLayer.Layer P 42

    module On (X : Pointed₀) (h : X →∙ K 53) where
      open ProbeRotationRows.On X h using (entry; row₀; row₁; row₂)
      S = Susp∙ (typ X)
      v : S →∙ E.L
      fst v x i = fst (cup-suspend (42 + shift P (fst i)) (entry (fst i))) x
      snd v = funExt (λ i → snd (cup-suspend (42 + shift P (fst i)) (entry (fst i))))

      module Along {B : Pointed₀} (q : B →∙ E.L) where
        module A = Rows.Along {U = X} q v P 41 E.fundamental (λ i → ∣ entry i ∣₂)
          using (module D; module E; module Given; RowsAgree; j)
        open A public using (j)

        abstract
          correct : A.RowsAgree
          correct i p = cong (coHomFun∙ (43 + shift P i) v) (E.reads (i , <→<ᵗ p))
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (43 + shift P i)) refl)
            ∙ cup-suspension-standard (42 + shift P i) ∣ entry i ∣₂

        Incident : (u i : ℕ) (b : fst (H (fiber∙ q) (42 + u))) → Type
        Incident u i b = coHomFun∙ (43 + u) A.E.evaluation (E.expression u (R i))
          ≡ fst (A.D.connecting (42 + u)) b
        module Given (c : isConnected 52 (typ X)) (g : X →∙ fiber∙ q)
          (a : fst (H (fiber∙ q) 46)) (b : fst (H (fiber∙ q) 53)) (d : fst (H (fiber∙ q) 55))
          (e₀ : Incident 4 0 a) (e₁ : Incident 11 1 b) (e₂ : Incident 13 2 d) where
          module J = LoopTrackSum.Along q X 50 c v g
          open J public using (projects) renaming (shift to shifted)
          abstract
            first : coHomFun∙ 46 J.shift a ≡ coHomFun∙ 46 g a
            first = J.formula 46 (54 , refl) a
              ∙ cong (AbGroupStr._+_ (snd (H X 46)) (coHomFun∙ 46 g a)) (A.Given.reads correct 4 a (R 0) tt e₀ ∙ row₀)
              ∙ AbGroupStr.+IdR (snd (H X 46)) _
            second : coHomFun∙ 53 J.shift b ≡ coHomFun∙ 53 g b
            second = J.formula 53 (47 , refl) b
              ∙ cong (AbGroupStr._+_ (snd (H X 53)) (coHomFun∙ 53 g b)) (A.Given.reads correct 11 b (R 1) tt e₁ ∙ row₁)
              ∙ AbGroupStr.+IdR (snd (H X 53)) _
            third : coHomFun∙ 55 J.shift d ≡ AbGroupStr._+_ (snd (H X 55)) (coHomFun∙ 55 g d) (SqRed⁺ 53 2 ∣ h ∣₂)
            third = J.formula 55 (45 , refl) d
              ∙ cong (AbGroupStr._+_ (snd (H X 55)) (coHomFun∙ 55 g d)) (A.Given.reads correct 13 d (R 2) tt e₂ ∙ row₂)

  open ST using (∣_∣₂)
  open IsGroupHom

  -- If the second nontrivial slot reads Sq³ Sq¹ u, changing the
  -- third nullhomotopy by Sq² u removes it, by the Adem relation.
  open import StableProfiles using (P2; P3; R3)
  open import AdamsStage using (Spots; module State)
  import ProbeLowWordsFour
  import ProbeThirdTracks
  import CoherentProbeTracks
  import TwentyRelativeDomain
  import TwentyRelativeStage as Stage

  module Over (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (v : Stage.At.Realization false X o ready presented) where
    module C = TwentyRelativeDomain.On false X o
    module V = Stage.At.W false X o ready presented using (module R)
    a = ∣ fst (v (0 , tt)) ∣₂
    b = ∣ fst (v (1 , tt)) ∣₂
    d = ∣ fst (v (2 , tt)) ∣₂

    module At-map (Y : Pointed₀) (connected : isConnected 52 (typ Y)) (u : Y →∙ K 51) where
      m = SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ u ∣₂)
      Result : (Y →∙ C.next) → Type
      Result g = (coHomFun∙ 46 g a ≡ 0ₕ∙ 46) × (coHomFun∙ 53 g b ≡ 0ₕ∙ 53)
        × (coHomFun∙ 55 g d ≡ 0ₕ∙ 55)
      private
        h = Sq⁺∙ 51 2 ∘∙ u
        module J = Incidence.On.Along Y h C.F.q using (Incident; module Given)
        module H₅₅ = AbGroupStr (snd (H Y 55))
        abstract
          r₀ : J.Incident 4 0 a
          r₀ = cong (V.R.High.pull 46 (37 , refl)) (sym (snd (v (0 , tt))))
            ∙ V.R.boundary 46 (37 , refl) a
          r₁ : J.Incident 11 1 b
          r₁ = cong (V.R.High.pull 53 (30 , refl)) (sym (snd (v (1 , tt))))
            ∙ V.R.boundary 53 (30 , refl) b
          r₂ : J.Incident 13 2 d
          r₂ = cong (V.R.High.pull 55 (28 , refl)) (sym (snd (v (2 , tt))))
            ∙ V.R.boundary 55 (28 , refl) d

      module Given (g : Y →∙ C.next)
        (first : coHomFun∙ 46 g a ≡ 0ₕ∙ 46) (second : coHomFun∙ 53 g b ≡ 0ₕ∙ 53) where
        Goal = T.∥ Σ[ g′ ∈ (Y →∙ C.next) ] (C.projection ∘∙ g′ ≡ C.projection ∘∙ g) × Result g′ ∥₁
        module M = CoherentProbeTracks.Over C.F.q using (Same; identity)
        Fixed = T.∥ Σ[ g′ ∈ (Y →∙ C.next) ] (C.projection ∘∙ g′ ≡ C.projection ∘∙ g) ×
          ((t : typ Y) → M.Same (fst g′ t) (fst g t)) × Result g′ ∥₁
        private
          module Tr = ProbeThirdTracks.From.For Y h C.F.q connected g using (keeps)
          module Z = J.Given connected g a b d r₀ r₁ r₂ using (first; projects; second; shifted; third)
          abstract
            change : coHomFun∙ 55 g d ≡ m → Result Z.shifted
            change p = (Z.first ∙ first) , (Z.second ∙ second) , (Z.third ∙
              cong₂ H₅₅._+_ p (ProbeLowWordsFour.same ∣ u ∣₂) ∙ At.red-two Y 55 m)

        abstract
          preserved : T.∥ (coHomFun∙ 55 g d ≡ 0ₕ∙ 55) ⊎ (coHomFun∙ 55 g d ≡ m) ∥₁ → Fixed
          preserved = T.rec T.squash₁ λ where
            (inl z) → T.∣ g , refl , (λ _ → M.identity _) , first , second , z ∣₁
            (inr p) → T.map (λ e → Z.shifted , e , (λ t → refl , Tr.keeps t) , change p)
              (Z.projects (isConnectedSubtr 3 41 (C.connected (fst ready))))

          obtain : T.∥ (coHomFun∙ 55 g d ≡ 0ₕ∙ 55) ⊎ (coHomFun∙ 55 g d ≡ m) ∥₁ → Goal
          obtain z = T.map (λ { (f , p , _ , e) → f , p , e }) (preserved z)

open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Determine the two low observations on a specialization of the
-- free fibre, then normalize the remaining bit on that same base.
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import StableProfiles using (P2; P3; R3)
open import AdamsStage using (Spots; module State)
open import ProbeFreeDomain using (B; L; x; z; w; iv; iz; insert)
open import ProbeFreeEntry using (row)
import TwentyRelativeDomain
import TwentyRelativeStage as Stage
import ProbeFreeFibre
import ProbeFreeRelations

import CoherentProbeTracks
import ProbePartialFibre as P

pr : P.Y →∙ K 55
pr = fst , refl

module Over (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (r : Stage.At.Realization false X o ready presented) where
  module C = TwentyRelativeDomain.On false X o
  module R = ProbeRotation.Over X o ready presented r using (a; b; d; module At-map)
  Normal : (Y : Pointed₀) → (Y →∙ C.next) → Type
  Normal Y g = (coHomFun∙ 46 g R.a ≡ 0ₕ∙ 46) × (coHomFun∙ 53 g R.b ≡ 0ₕ∙ 53)
    × (coHomFun∙ 55 g R.d ≡ 0ₕ∙ 55)

  module From (f : B →∙ P.Y)
    (on-z : ∣ (pr ∘∙ f) ∘∙ iz ∣₂ ≡ SqRed⁺ 53 2 ∣ idfun∙ (K 53) ∣₂)
    (on-v : ∣ (pr ∘∙ f) ∘∙ iv ∣₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ idfun∙ (K 51) ∣₂)) where
    F = fiber∙ f
    p : F →∙ B
    p = fst , refl

    module Along (Y : Pointed₀) (c : isConnected 52 (typ Y)) (h : Y →∙ L)
      (zero₄ : coHomFun∙ 55 (insert ∘∙ h) (row 4) ≡ 0ₕ∙ 55)
      (y : Y →∙ F) (e : p ∘∙ y ≡ insert ∘∙ h)
      (g : F →∙ C.next) where
      private
        module M = ProbeFreeLine.On Y h zero₄ using (left; m; right; u)
        low : coHomFun∙ 46 g R.a ≡ 0ₕ∙ 46
        low = ProbeFreeFibre.Over.vacant P.D P.cD f _
        module A = ProbeLowCycle.Over.For false X o ready presented r F g low
          using (first; p; q; second)
        i = g ∘∙ y

        abstract
          first : coHomFun∙ 46 i R.a ≡ 0ₕ∙ 46
          first = sym (Functor.compose ℤ/2 46 y g R.a)
            ∙ cong (coHomFun∙ 46 y) low ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 46 y))

          step : (coHomFun∙ 53 y A.p ≡ 0ₕ∙ 53)
            × T.∥ (coHomFun∙ 55 y A.q ≡ 0ₕ∙ 55) ⊎ (coHomFun∙ 55 y A.q ≡ M.m) ∥₁
          step = ProbeFreeRelations.Over.Given.On.read-out P.D P.cD f on-z on-v
            Y h y e M.m M.left M.right A.p A.q A.first A.second

          second : coHomFun∙ 53 i R.b ≡ 0ₕ∙ 53
          second = sym (Functor.compose ℤ/2 53 y g R.b) ∙ fst step

          third : T.∥ (coHomFun∙ 55 i R.d ≡ 0ₕ∙ 55) ⊎ (coHomFun∙ 55 i R.d ≡ M.m) ∥₁
          third = T.map (λ where
            (inl z) → inl (sym (Functor.compose ℤ/2 55 y g R.d) ∙ z)
            (inr p) → inr (sym (Functor.compose ℤ/2 55 y g R.d) ∙ p)) (snd step)

      abstract
        obtain : T.∥ Σ[ b ∈ (Y →∙ C.next) ]
          (C.projection ∘∙ b ≡ C.projection ∘∙ (g ∘∙ y)) × Normal Y b ∥₁
        obtain = R.At-map.Given.obtain Y c M.u i first second third

        preserved : T.∥ Σ[ b ∈ (Y →∙ C.next) ]
          (C.projection ∘∙ b ≡ C.projection ∘∙ (g ∘∙ y))
          × ((u : typ Y) → CoherentProbeTracks.Over.Same C.F.q (fst b u) (fst g (fst y u)))
          × Normal Y b ∥₁
        preserved = R.At-map.Given.preserved Y c M.u i first second third
