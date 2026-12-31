{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSingleBit where

-- Of the three words with odd leading exponent in degree twelve,
-- only (9,3) survives the two fibre relations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import SteenrodCoefficient using (module B; module Window)
open import BinarySubspace using (has; base; add; prop)
open import TowerProbeFibres using (t; f; j; target; module β; module I)
open import TowerProbeRange public using (pull54; pull59)
import BinaryLineKernel
import IntegralCoordinateKernel
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import TowerProbeRange
open ST using (∣_∣₂; squash₂)
open IsGroupHom

module Over (gen : Window.Basis.Generate 61 1) (ext : Window.Basis.Extend 50 12) where
  module Q = I.Product (K 62)
  private module W = Window 50 12 using (module Read; extend; u)
  private module J = Window 61 1 using (all; on-point; u)
  module D = Window 61 2
  module V = AbGroupStr (snd (H target 63))
  module A = AbGroupStr (snd (H (K 51) 63))
  module O = AbGroupStr (snd (H (K 51) 64))
  module X = AbGroupStr (snd (H (K 62) 63))
  c : isConnected 3 (typ (K 62))
  c = isConnectedSubtr 3 60 (isConnectedEM 62)
  pull : {X Y : Pointed₀} (d : ℕ) → X →∙ Y → AbGroupHom (H Y d) (H X d)
  pull = coHomHom∙ {G = ℤ/2}
  pr = pull 63 Q.p
  res = pull 63 Q.j
  read = pull 63 f

  a : fst (H (K 62) 63)
  a = SqRed⁺ 62 1 J.u
  b : fst (H target 63)
  b = ∣ I.s ∘∙ Q.q ∣₂

  private module L = BinaryLineKernel.At (H (K 62) 63) (At.red-two (K 62) 63) a
  private module R = BinaryLineKernel.At (H target 63) (At.red-two target 63) b using (line; on)
  module M = IntegralCoordinateKernel.At.Over.Cases 62 (K 62) c
    (has R.line) (prop R.line) (base R.line) R.on

  abstract
    cases : (x : fst (H (K 62) 63)) → has L.line x
    cases = J.all gen
      (has L.line) (prop L.line) (base L.line) (add L.line)
      (T.∣ inr (sym (J.on-point (1 ∷ []) refl) ∙ transportRefl a) ∣₁ , tt)

    reduction : ∣ I.s ∘∙ β.β ∣₂ ≡ a
    reduction = T.rec (squash₂ _ _) (λ where
      (inl z) → Empty.rec (β.nonzero z)
      (inr p) → p) (cases ∣ I.s ∘∙ β.β ∣₂)

    left : fst read (fst pr a) ≡ SqRed⁺ 62 1 (SqRed⁺ 52 10 (SqRed⁺ 51 1 W.u))
    left = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

    right : fst read b ≡ SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 52 2 (SqRed⁺ 51 1 W.u)))
    right = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
      ∙ cong (coHomFun∙ 63 t) reduction
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

  test₁ : Word → Bool
  test₁ (9 ∷ 3 ∷ []) = true
  test₁ _ = false
  ℓ₁ = W.extend ext test₁
  l = fst ℓ₁
  module L₁ = W.Read l test₁ (snd ℓ₁)
  module Range = TowerProbeRange.S.Range 63 (38 , refl)
  private module Co = Functor ℤ/2 63 using (compose; constant; homotopy)

  abstract
    l-left : fst l (fst read (fst pr a)) ≡ false
    l-left = cong (fst l) (left ∙ sym (transportRefl (SqRed⁺ 62 1 (SqRed⁺ 52 10 (SqRed⁺ 51 1 W.u)))))
      ∙ L₁.project (1 ∷ 10 ∷ 1 ∷ []) refl ∙ L₁.compute 3 (1 ∷ 10 ∷ 1 ∷ []) tt

    l-right : fst l (fst read b) ≡ false
    l-right = cong (fst l) (right ∙ sym (transportRefl (SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 52 2 (SqRed⁺ 51 1 W.u))))))
      ∙ L₁.project (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) refl ∙ L₁.compute 3 (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) tt

    low : (y : fst (H target 63)) → fst res y ≡ X.0g → fst l (fst read y) ≡ false
    low y e = T.rec (B.is-set _ _) (λ where
      (inl p) → cong (fst l) (cong (fst read) p ∙ pres1 (snd read)) ∙ pres1 (snd l)
      (inr p) → cong (fst l) (cong (fst read) p) ∙ l-right) (M.kernel y e)

    kills : (y : fst (H target 63)) → fst l (fst read y) ≡ false
    kills y = T.rec (B.is-set _ _) (λ where
      (inl p) → low y p
      (inr p) → sym (B.+IdR _) ∙ cong₂ B._+_ refl (sym l-left)
        ∙ sym (pres· (snd l) _ _) ∙ cong (fst l) (sym (pres· (snd read) y (fst pr a)))
        ∙ low (y V.+ fst pr a)
            (pres· (snd res) y (fst pr a) ∙ cong₂ X._+_ p section ∙ At.red-two (K 62) 63 a)) (cases (fst res y))
      where
      section : fst res (fst pr a) ≡ a
      section = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

    kernel : (x : fst (H (K 51) 63)) → coHomFun∙ 63 j x ≡ 0ₕ∙ 63 → fst l x ≡ false
    kernel x p = T.rec (B.is-set _ _) (λ { (v , t) → cong (fst l) (sym t) ∙ kills v })
      (Range.from-target x p)

    dies : (y : fst (H target 63)) → coHomFun∙ 63 j (fst read y) ≡ 0ₕ∙ 63
    dies y = Co.compose j f y ∙ Co.homotopy (f ∘∙ j) (const∙ _ _) (λ x → snd x) y
      ∙ Co.constant _ _ y
