{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveFiniteResidual where

-- The exceptional comparison through degree 19 for all coefficients,
-- and in degree 20 for finitely covered coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)

private module LengthFiveCoefficients where
  -- The marked length-five map computes the entire first coefficient
  -- group on the double suspension fibre.
  import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Equiv.Properties using (congEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙; isHomogeneousEM)
  open import LoopDetection using (Killed)
  open import ColumnShift using (Connected)
  open import FiniteSurjections using (Covered; via)
  open import FiveResidual using (F; Ω₄)
  open import LengthFiveClear using (Period)
  open import ResidualRelation using (Σ₄; adj)
  import LengthFive
  import LengthFiveTest
  import LengthFiveTop
  import PowerConeCoefficients

  module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
    Y = EM∙ A 21
    Z = EM∙ A 22
    private
      shift : EM∙ A 17 ≡ Ω₄ Y
      shift = EM≃ΩEM+1∙ 17 ∙ cong Ω (EM≃ΩEM+1∙ 18
        ∙ cong Ω (EM≃ΩEM+1∙ 19 ∙ cong Ω (EM≃ΩEM+1∙ 20)))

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

      vanish : Period → Covered (fst A) → Connected (F →∙ EM∙ A 20)
      vanish per k = LengthFiveTop.At.vanish A h per (small k)

open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import LoopDetection using (Mod; Killed)
open import ColumnShift using (Connected; by-equiv)
open import FibreCohomology using (fibre)
open import FiveResidual using (F; Ω₄; T; Y; Clear)
open import FiveResidualNext using (Later)
open import FiniteCoefficientDetection using (Test)
import FiveResidual
import FiveHopfBase as Cone
import LengthFive as L
import LengthFiveClear as Row
private module Top = LengthFiveCoefficients using (module At)
import TestEmbedding
import DesuspendTest as S
import LoopFullyFaithful

Comparison : Pointed₀ → Type₁
Comparison W = Σ[ τ ∈ (F →∙ W) ] Mod 5 (π'LES.fib τ) 19 × Test 5 (π'LES.fib τ) 20
Last : Type₁
Last = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 25)

private
  abstract
    step : (A : AbGroup ℓ-zero) (k : ℕ) (P : Pointed₀) (c : isConnected (3 + k) (typ P)) (n : ℕ)
      → 3 + n ≤ 2 + (suc k + suc k)
      → Connected (P →∙ EM∙ A (suc n)) → Connected (Ω P →∙ EM∙ A n)
    step A k P cl n b a = subst (λ Z → Connected (Ω P →∙ Z)) (sym (EM≃ΩEM+1∙ n))
      (isOfHLevelRespectEquiv 0
        (ST.map Ω→ , by-equiv _ (LoopFullyFaithful.For.loop k P cl (3 + n) _ b (hLevelEM A (suc n)))) a)

  module At (p : L.Link) (per : Row.Period) (clear : Clear) (later : Later) (last : Last) where
    open FiveResidual.At p using (module C; module D; shift)
    L₀ = Ω₄ C.T

    abstract
      twenty : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 20)
      twenty A = D.later A (subst (λ Z → Connected (Z →∙ EM∙ A 24)) (sym shift) (later A))

      next : (A : AbGroup ℓ-zero) → Connected (L₀ →∙ EM∙ A 21)
      next A = step A 16 _ D.c₃ 21 (12 , refl) (step A 17 _ D.c₂ 22 (13 , refl)
        (step A 18 _ D.c₁ 23 (14 , refl) (step A 19 C.T Cone.connected 24 (15 , refl)
          (subst (λ Z → Connected (Z →∙ EM∙ A 25)) (sym shift) (last A)))))

      base : (A : AbGroup ℓ-zero) → Killed 5 (AbGroup→Group A) → S.Test D.τ (EM∙ A 19)
      base A h = TestEmbedding.advance D.τ A 18 (D.lower A (C.At.test A h))
        (D.vanish A (subst (λ Z → Connected (Z →∙ EM∙ A 23)) (sym shift) (clear A)))
        (Row.With.vanish A h per)

      previous : Mod 5 (π'LES.fib D.τ) 19
      previous A h = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 19
        (TestEmbedding.For.embed D.τ A 19 (base A h) (twenty A)) (pt L₀)

      current : Test 5 (π'LES.fib D.τ) 20
      current A h k = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 20
        (TestEmbedding.For.embed D.τ A 20 (TestEmbedding.advance D.τ A 19 (base A h)
          (twenty A) (Top.At.vanish A h per k)) (next A)) (pt L₀)

      result : Comparison Y
      result = subst (λ Z → Comparison (Ω₄ Z)) shift (D.τ , previous , current)

abstract
  exists : Row.Period → Clear → Later → Last → PT.∥ Comparison Y ∥₁
  exists per one two three = PT.map (λ p → At.result p per one two three) L.exists
