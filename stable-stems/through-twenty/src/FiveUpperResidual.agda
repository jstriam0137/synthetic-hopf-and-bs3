{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveUpperResidual where

-- Comparisons through degrees 21 to 23 require only finite
-- covers of the coefficients above degree 19.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST

private module LengthFiveExtension where
  -- The coefficient test in degree 22 on the double suspension
  -- fibre. The first possible obstruction is killed by 48.
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
  open import LoopDetection using (Killed)
  open import StemSeven.TorsionTransfer using (inverse)
  open import ColumnShift using (Connected)
  open import LengthFive using (X; c)
  open import FiveResidual using (F; Ω₄)
  open import LengthFiveClear using (Period)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
  open import FiveResidual using () renaming (module Q to Exact)
  open import PeriodCharts using (along)
  import CyclicKernelMultiple
  import DoubleUnit
  import GraphEdge
  import GraphLoop
  import ExtendedGraphRange
  import NextGraphColumn
  import LengthFiveClear
  import ThreeTranslation
  import CoprimeLoops

  private
    maps : (Y : Pointed₀) → Ω (F →∙ Y ∙) ≡ (F →∙ Ω Y ∙)
    maps Y = ua∙ {A = Ω (F →∙ Y ∙)} {B = (F →∙ Ω Y ∙)} (isoToEquiv (ΩfunExtIso F Y)) refl

  Low = Killed 2 (π'Gr 4 X)

  abstract
    first : Period → Low → Killed 48 (π'Gr 4 F)
    first per low = CyclicKernelMultiple.extension (Exact.B→fib 4) (Exact.fib→A 4)
      (Exact.Ker-fib→A⊂Im-B→fib 4) 24 2
      (along 24 (GroupIso→GroupEquiv (DoubleUnit.On.At.e X 5)) per) low

  module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
    module Q = NextGraphColumn.At A h using (connected; height)
    module G = GraphLoop.At X c using (C; base; loops)
    private
      descent : (j : ℕ) → Ω (F →∙ EM∙ A (suc j) ∙) ≡ (F →∙ EM∙ A j ∙)
      descent j = maps _ ∙ cong (λ W → (F →∙ W ∙)) (sym (EM≃ΩEM+1∙ j))

      module Above (n : ℕ) (b : Connected (G.C (EM∙ A (7 + n))))
        (height : isOfHLevel 7 (G.C (EM∙ A (7 + n)))) where
        Z = EM∙ A (8 + n)
        Y = EM∙ A (7 + n)
        module D = ExtendedGraphRange.At Z (2 + n) (hLevelEM A (8 + n)) using (module With; V)
        V = (F →∙ EM∙ A (3 + n) ∙)
        y : Y ≡ Ω Z
        y = EM≃ΩEM+1∙ (7 + n)
        shift : EM∙ A (3 + n) ≡ Ω (Ω₄ Z)
        shift = EM≃ΩEM+1∙ (3 + n) ∙ cong Ω (EM≃ΩEM+1∙ (4 + n)
          ∙ cong Ω (EM≃ΩEM+1∙ (5 + n) ∙ cong Ω (EM≃ΩEM+1∙ (6 + n)))) ∙ cong Ω₄ y
        v : V ≡ D.V
        v = cong (λ W → (F →∙ W ∙)) shift

        abstract
          ready : Connected (G.base Z ≡ G.base Z)
          ready = GraphEdge.along (invEquiv (G.loops Z)) (subst (λ W → Connected (G.C W)) y b)

          level : isOfHLevel 7 (G.base Z ≡ G.base Z)
          level = isOfHLevelRespectEquiv 7 (invEquiv (G.loops Z)) (subst (λ W → isOfHLevel 7 (G.C W)) y height)

          vanish : Period → Low → Connected (F →∙ EM∙ A n) → Connected (F →∙ EM∙ A (3 + n))
          vanish per low u = subst (λ W → Connected (typ W)) (sym v)
            (D.With.conclude 24 ThreeTranslation.homogeneous (ThreeTranslation.period per)
              (G.base Z) ready level (subst (CoprimeLoops.Cancel 24 1) v
                (CoprimeLoops.cohomology F A 5 23 (3 + n) 1 h (inverse 5 24 4 19 refl)))
              48 (first per low) (subst (CoprimeLoops.Cancel 48 4) v
                (CoprimeLoops.cohomology F A 5 47 (3 + n) 4 h (inverse 5 48 2 19 refl)))
              (subst (λ W → Connected (typ W)) (sym (cong (Ω^ 2) (descent (2 + n))
                ∙ cong Ω (descent (suc n)) ∙ descent n) ∙ cong (Ω^ 3) v) u))

    abstract
      twenty-two : Period → Low → Connected (F →∙ EM∙ A 22)
      twenty-two per low = Above.vanish 19 Q.connected Q.height per low (LengthFiveClear.With.vanish A h per)

private module LengthFiveReadout where
  -- The marked length-five map computes the entire first coefficient
  -- group on the double suspension fibre.

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  import Cubical.HITs.PropositionalTruncation as T

  private module ConeUpperCoefficients where
    -- A self-map of K(ℤ,d) has cone cohomology in degree d+1
    -- covered by the coefficient group. We need only the surjection,
    -- uniformly in the self-map.
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Path using (compPathlEquiv)
    open import Cubical.Data.Nat using (ℕ; suc; +-zero)
    open import Cubical.Functions.Surjection using (isSurjection)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Loopspace using (ΩfunExtIso)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; EM≃ΩEM+1∙)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (pointedConeMappingIso)
    open import FiniteSurjections using (Covered; along)
    open import ColumnShift using (move)
    import TruncationColumn
    import OddJames

    module At (n : ℕ) (A : AbGroup ℓ-zero) where
      module V = TruncationColumn.Integral n A using (K; X; Z; connected; d)
      open V using (d; X; K; Z)
      Y = EM∙ A d
      module R = TruncationColumn.On X (suc d) Y using (module At; restrict)
      u = const∙ K Z

      private
        loops : (u ≡ u) ≃ fst A
        loops = compEquiv (isoToEquiv (ΩfunExtIso K Z))
          (compEquiv (pathToEquiv (cong (K →∙_) (sym (EM≃ΩEM+1∙ d))))
          (compEquiv (R.restrict , R.At.equivalence (hLevelEM A d))
          (pathToEquiv (cong (λ j → X →∙ EM∙ A j) (sym (+-zero d)) ∙ OddJames.On.sphere A d 0))))

      module On (f : K →∙ K) where
        C = P.cofib∙ (fst f)
        M = ST.∥ C →∙ Z ∥₂
        private
          Q : (K →∙ Z) → Type
          Q a = a ∘∙ f ≡ u
          pair = isoToEquiv (pointedConeMappingIso f Z)
          e : Q u ≃ fst A
          e = compEquiv (invEquiv (compPathlEquiv (→∙Homogeneous≡ (isHomogeneousEM (suc d)) refl))) loops

        class : fst A → M
        class x = ST.∣ fst pair (u , invEq e x) ∣₂

        abstract
          onto : isSurjection class
          onto = ST.elim (λ _ → isProp→isSet T.squash₁) λ q →
            let a , p = invEq pair q in
            T.map (λ { (v , t) → v , t ∙ cong ST.∣_∣₂ (secEq pair q) }) (all a p)
            where
            P₀ : (a : K →∙ Z) → Type
            P₀ a = (p : Q a) → T.∥ fiber class ST.∣ fst pair (a , p) ∣₂ ∥₁
            all : (a : K →∙ Z) → P₀ a
            all = move V.connected u P₀ (λ _ → isPropΠ λ _ → T.squash₁)
              (λ p → T.∣ fst e p , cong (λ z → ST.∣ fst pair (u , z) ∣₂) (retEq e p) ∣₁)

          covered : Covered (fst A) → Covered M
          covered = along class onto

  import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Equiv.Properties using (congEquiv)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙; isHomogeneousEM)
  open import LoopDetection using (Killed)
  open import ColumnShift using (Connected; by-equiv)
  open import FiniteSurjections using (Covered; via)
  open import FiveResidual using (F; Ω₄)
  open import LengthFiveClear using (Period)
  open import ResidualRelation using (Σ₄; adj)
  import LengthFive
  import LengthFiveTest
  import LengthFiveNext

  import PowerConeCoefficients

  module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
    Y = EM∙ A 21
    Z = EM∙ A 22
    private
      shift : EM∙ A 17 ≡ Ω₄ Y
      shift = EM≃ΩEM+1∙ 17 ∙ cong Ω (EM≃ΩEM+1∙ 18
        ∙ cong Ω (EM≃ΩEM+1∙ 19 ∙ cong Ω (EM≃ΩEM+1∙ 20)))

      upper : EM∙ A 18 ≡ Ω₄ Z
      upper = EM≃ΩEM+1∙ 18 ∙ cong Ω (EM≃ΩEM+1∙ 19
        ∙ cong Ω (EM≃ΩEM+1∙ 20 ∙ cong Ω (EM≃ΩEM+1∙ 21)))

      maps : (X : Pointed₀) → (const∙ X Z ≡ const∙ X Z) ≃ (X →∙ Y)
      maps X = compEquiv (isoToEquiv (ΩfunExtIso X Z))
        (pathToEquiv (cong (X →∙_) (sym (EM≃ΩEM+1∙ 21))))

    module With (p : LengthFive.Link) where
      module C = LengthFiveTest.With p using (module At; T)
      private
        e : (C.T →∙ Z) ≃ (Σ₄ F →∙ Z)
        e = _ , C.At.test A h
        z : fst e (const∙ C.T Z) ≡ const∙ (Σ₄ F) Z
        z = →∙Homogeneous≡ (isHomogeneousEM 22) refl
        compare : (C.T →∙ Y) ≃ (Σ₄ F →∙ Y)
        compare = compEquiv (invEquiv (maps C.T)) (compEquiv
          (congEquiv {x = const∙ C.T Z} {y = const∙ C.T Z} e)
          (compEquiv (pathToEquiv λ i → z i ≡ z i) (maps (Σ₄ F))))

      abstract
        read-upper : (C.T →∙ Z) ≃ (F →∙ EM∙ A 18)
        read-upper = compEquiv e (compEquiv (isoToEquiv (adj F Z))
          (pathToEquiv (cong (F →∙_) (sym upper))))

        read : (F →∙ EM∙ A 17) ≃ fst A
        read = compEquiv (pathToEquiv (cong (F →∙_) shift))
          (compEquiv (invEquiv (isoToEquiv (adj F Y))) (compEquiv (invEquiv compare)
            (PowerConeCoefficients.At.With.read 19 4 A h)))

    abstract
      small : Covered (fst A) → Covered ST.∥ F →∙ EM∙ A 17 ∥₂
      small k = T.rec T.squash₁ (λ p → via
        (invEquiv (compEquiv (ST.setTruncIdempotent≃
          (Cubical.Foundations.HLevels.isOfHLevelRespectEquiv 2 (invEquiv (With.read p))
            (Cubical.Algebra.AbGroup.Base.AbGroupStr.is-set (snd A)))) (With.read p))) k) LengthFive.exists

      small-upper : Covered (fst A) → Covered ST.∥ F →∙ EM∙ A 18 ∥₂
      small-upper k = T.rec T.squash₁ (λ p → via (ST.map _ , by-equiv _ (snd (With.read-upper p)))
        (ConeUpperCoefficients.At.On.covered 20 A LengthFive.μ∙ k)) LengthFive.exists

      twenty : Period → Covered (fst A) → Connected (F →∙ EM∙ A 20)
      twenty per k = LengthFiveNext.At.twenty A h per (small k)

      twenty-one : Period → Covered (fst A) → Connected (F →∙ EM∙ A 21)
      twenty-one per k = LengthFiveNext.At.twenty-one A h per (small k) (small-upper k)

open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import LoopDetection using (Mod; Killed)
open import ColumnShift using (Connected; by-equiv)
open import FibreCohomology using (fibre)
open import FiveResidual using (F; Ω₄; T; Y; Clear)
open import FiveResidualNext using (Later)
open import FiniteSurjections using (Covered)
open import FiniteCoefficientDetection using (Test)
import FiveResidual
import FiveHopfBase as Cone
import LengthFive as L
import LengthFiveClear as Row

private module Above = LengthFiveExtension using (module At; Low)
import TestEmbedding
import DesuspendTest as S
import LoopFullyFaithful

Through : ℕ → Pointed₀ → Type₁
Through n W = Σ[ τ ∈ (F →∙ W) ] Mod 5 (π'LES.fib τ) 19 × Test 5 (π'LES.fib τ) n

Comparison = Through 21
Extension = Through 22

Top : Type₁
Top = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 27)

Last : Type₁
Last = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 25)

Highest : Type₁
Highest = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 26)

End : Type₁
End = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 28)

Source : Type₁
Source = (A : AbGroup ℓ-zero) → Killed 5 (AbGroup→Group A) → Connected (F →∙ EM∙ A 23)

private
  abstract
    step : (A : AbGroup ℓ-zero) (k : ℕ) (P : Pointed₀) (c : isConnected (3 + k) (typ P)) (n : ℕ)
      → 3 + n ≤ 2 + (suc k + suc k)
      → Connected (P →∙ EM∙ A (suc n)) → Connected (Ω P →∙ EM∙ A n)
    step A k P cl n b a = subst (λ Z → Connected (Ω P →∙ Z)) (sym (EM≃ΩEM+1∙ n))
      (isOfHLevelRespectEquiv 0
        (ST.map Ω→ , by-equiv _ (LoopFullyFaithful.For.loop k P cl (3 + n) _ b (hLevelEM A (suc n)))) a)

  module At (p : L.Link) (per : Row.Period) (clear : Clear) (later : Later) (last : Last) (highest : Highest) where
    open FiveResidual.At p using (module C; module D; shift)
    L₀ = Ω₄ C.T

    abstract
      twenty : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 20)
      twenty A = D.later A (subst (λ Z → Connected (Z →∙ EM∙ A 24)) (sym shift) (later A))

      next : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 21)
      next A = step A 16 _ D.c₃ 21 (12 , refl) (step A 17 _ D.c₂ 22 (13 , refl)
        (step A 18 _ D.c₁ 23 (14 , refl) (step A 19 C.T Cone.connected 24 (15 , refl)
          (subst (λ Z → Connected (Z →∙ EM∙ A 25)) (sym shift) (last A)))))

      final : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 22)
      final A = step A 16 _ D.c₃ 22 (11 , refl) (step A 17 _ D.c₂ 23 (12 , refl)
        (step A 18 _ D.c₁ 24 (13 , refl) (step A 19 C.T Cone.connected 25 (14 , refl)
          (subst (λ Z → Connected (Z →∙ EM∙ A 26)) (sym shift) (highest A)))))

      base : (A : AbGroup ℓ-zero) → Killed 5 (AbGroup→Group A) → S.Test D.τ (EM∙ A 19)
      base A h = TestEmbedding.advance D.τ A 18 (D.lower A (C.At.test A h))
        (D.vanish A (subst (λ Z → Connected (Z →∙ EM∙ A 23)) (sym shift) (clear A)))
        (Row.With.vanish A h per)

      previous : Mod 5 (π'LES.fib D.τ) 19
      previous A h = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 19
        (TestEmbedding.For.embed D.τ A 19 (base A h) (twenty A)) (pt L₀)

      test₂₁ : (A : AbGroup ℓ-zero) → Killed 5 (AbGroup→Group A) →
        Covered (fst A) → S.Test D.τ (EM∙ A 21)
      test₂₁ A h k = TestEmbedding.advance D.τ A 20
        (TestEmbedding.advance D.τ A 19 (base A h) (twenty A) (LengthFiveReadout.At.twenty A h per k))
        (next A) (LengthFiveReadout.At.twenty-one A h per k)

      current : Test 5 (π'LES.fib D.τ) 21
      current A h k = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 21
        (TestEmbedding.For.embed D.τ A 21 (test₂₁ A h k) (final A)) (pt L₀)

      result : Comparison Y
      result = subst (λ Z → Comparison (Ω₄ Z)) shift (D.τ , previous , current)

    module Next (low : Above.Low) (top : Top) where
      abstract
        extra : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 23)
        extra A = step A 16 _ D.c₃ 23 (10 , refl) (step A 17 _ D.c₂ 24 (11 , refl)
          (step A 18 _ D.c₁ 25 (12 , refl) (step A 19 C.T Cone.connected 26 (13 , refl)
            (subst (λ Z → Connected (Z →∙ EM∙ A 27)) (sym shift) (top A)))))

        test₂₂ : (A : AbGroup ℓ-zero) → Killed 5 (AbGroup→Group A) →
          Covered (fst A) → S.Test D.τ (EM∙ A 22)
        test₂₂ A h k = TestEmbedding.advance D.τ A 21 (test₂₁ A h k)
          (final A) (Above.At.twenty-two A h per low)

        above : Test 5 (π'LES.fib D.τ) 22
        above A h k = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 22
          (TestEmbedding.For.embed D.τ A 22 (test₂₂ A h k) (extra A)) (pt L₀)

        extended : Extension Y
        extended = subst (λ Z → Extension (Ω₄ Z)) shift (D.τ , previous , above)

      module Finish (end : End) (source : Source) where
        abstract
          target : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 24)
          target A = step A 16 _ D.c₃ 24 (9 , refl) (step A 17 _ D.c₂ 25 (10 , refl)
            (step A 18 _ D.c₁ 26 (11 , refl) (step A 19 C.T Cone.connected 27 (12 , refl)
              (subst (λ Z → Connected (Z →∙ EM∙ A 28)) (sym shift) (end A)))))

          last-test : Test 5 (π'LES.fib D.τ) 23
          last-test A h k = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 23
            (TestEmbedding.For.embed D.τ A 23 (TestEmbedding.advance D.τ A 22 (test₂₂ A h k)
              (extra A) (source A h)) (target A)) (pt L₀)

          finished : Through 23 Y
          finished = subst (λ Z → Through 23 (Ω₄ Z)) shift (D.τ , previous , last-test)

abstract
  exists : Row.Period → Clear → Later → Last → Highest → PT.∥ Comparison Y ∥₁
  exists per one two three four = PT.map (λ p → At.result p per one two three four) L.exists

  extended : Row.Period → Above.Low → Clear → Later → Last → Highest → Top → PT.∥ Extension Y ∥₁
  extended per low one two three four five = PT.map
    (λ p → At.Next.extended p per one two three four low five) L.exists

  through : Row.Period → Above.Low → Clear → Later → Last → Highest → Top → End → Source →
    PT.∥ Through 23 Y ∥₁
  through per low one two three four five six source = PT.map
    (λ p → At.Next.Finish.finished p per one two three four low five six source) L.exists
