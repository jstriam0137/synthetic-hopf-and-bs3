{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeFibreReadings where

-- The two relations define independent classes in degree 63.
-- The possible degree-64 relation is already zero by Adem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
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
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import SteenrodCoefficient using (module B; module Window)
open import BinarySubspace using (has; base; add; prop)
open import TowerProbeFibres using (q; t; f; V′; j; target; module β; module I)
open import TowerProbeRange public using (pull54; pull59)
import BinaryLineKernel
import IntegralCoordinateKernel
import SingleEMBasis
open ST using (∣_∣₂; squash₂)
open IsGroupHom

private
  module Q = I.Product (K 62) using (module Connected; j; p; q)
  module W = Window 50 12 using (module Read; extend; u)
  module J = Window 61 1 using (all; on-point; u)
  module D = Window 61 2 using (all; on-point)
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

  module L = BinaryLineKernel.At (H (K 62) 63) (At.red-two (K 62) 63) a using (line)
  module R = BinaryLineKernel.At (H target 63) (At.red-two target 63) b
  module M = IntegralCoordinateKernel.At.Over.Cases 62 (K 62) c
    (has R.line) (prop R.line) (base R.line) R.on using (kernel)

  abstract
    cases : (x : fst (H (K 62) 63)) → has L.line x
    cases = J.all (SingleEMBasis.Window.generate 61 1 (60 , refl))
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

  test₁ test₂ : Word → Bool
  test₁ (11 ∷ 1 ∷ []) = true
  test₁ _ = false
  test₂ (9 ∷ 2 ∷ 1 ∷ []) = true
  test₂ _ = false
  module F = SingleEMBasis.Window 50 12 (38 , refl) using (extend)
  ℓ₁ = W.extend F.extend test₁
  ℓ₂ = W.extend F.extend test₂
  l = fst ℓ₁
  h = fst ℓ₂
  module L₁ = W.Read l test₁ (snd ℓ₁) using (compute; project)
  module L₂ = W.Read h test₂ (snd ℓ₂) using (compute; project)

  abstract
    l-left : fst l (fst read (fst pr a)) ≡ true
    l-left = cong (fst l) (left ∙ sym (transportRefl (SqRed⁺ 62 1 (SqRed⁺ 52 10 (SqRed⁺ 51 1 W.u)))))
      ∙ L₁.project (1 ∷ 10 ∷ 1 ∷ []) refl ∙ L₁.compute 3 (1 ∷ 10 ∷ 1 ∷ []) tt

    l-right : fst l (fst read b) ≡ false
    l-right = cong (fst l) (right ∙ sym (transportRefl (SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 52 2 (SqRed⁺ 51 1 W.u))))))
      ∙ L₁.project (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) refl ∙ L₁.compute 3 (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) tt

    h-right : fst h (fst read b) ≡ true
    h-right = cong (fst h) (right ∙ sym (transportRefl (SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 52 2 (SqRed⁺ 51 1 W.u))))))
      ∙ L₂.project (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) refl ∙ L₂.compute 3 (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) tt

    low : (y : fst (H target 63)) → fst res y ≡ X.0g → fst l (fst read y) ≡ false
    low y e = T.rec (B.is-set _ _) (λ where
      (inl p) → cong (fst l) (cong (fst read) p ∙ pres1 (snd read)) ∙ pres1 (snd l)
      (inr p) → cong (fst l) (cong (fst read) p) ∙ l-right) (M.kernel y e)

    independent : isInjective read
    independent y z = T.rec (V.is-set _ _) (λ where
      (inl p) → R.detects read (λ k → true≢false (sym h-right ∙ cong (fst h) k ∙ pres1 (snd h))) y (M.kernel y p) z
      (inr p) → Empty.rec (true≢false (sym l-left ∙ cong (fst l)
        (sym (A.+IdL _) ∙ cong₂ A._+_ (sym z) refl ∙ sym (pres· (snd read) y (fst pr a)))
        ∙ low (y V.+ fst pr a)
            (pres· (snd res) y (fst pr a) ∙ cong₂ X._+_ p section ∙ At.red-two (K 62) 63 a)))) (cases (fst res y))
      where
      section : fst res (fst pr a) ≡ a
      section = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

  module V₆₄ = AbGroupStr (snd (H target 64))
  module X₆₄ = AbGroupStr (snd (H (K 62) 64))
  module A₅₁ = At (K 51) using (module R)
  module P = Window 50 13 using (module G; module R)
  pr′ = pull 64 Q.p
  res′ = pull 64 Q.j
  read′ = pull 64 f
  g = pull 64 q

  abstract
    zero-square : fst g (SqRed⁺ 62 2 J.u) ≡ O.0g
    zero-square = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)
      ∙ A₅₁.R.faithful 64 (SqRed⁺ 62 2 (SqRed⁺ 52 10 (SqRed⁺ 51 1 W.u))) O.0g
        (A₅₁.R.word-agrees 51 (2 ∷ 10 ∷ 1 ∷ []) W.u
          ∙ sym (P.G.+IdR _) ∙ P.R.cancels 4 ((2 ∷ 10 ∷ 1 ∷ []) ∷ []) refl
          ∙ sym (pres1 (snd (A₅₁.R.embed 64))))

    zero-first : (z : fst (H (K 62) 64)) → fst g z ≡ O.0g
    zero-first = D.all (SingleEMBasis.Window.generate 61 2 (59 , refl))
      (λ z → fst g z ≡ O.0g) (λ _ → O.is-set _ _) (pres1 (snd g))
      (λ x y a b → pres· (snd g) x y ∙ cong₂ O._+_ a b ∙ O.+IdL _)
      (cong (fst g) (sym (D.on-point (2 ∷ []) refl) ∙ transportRefl (SqRed⁺ 62 2 J.u)) ∙ zero-square , tt)

    section′ : (z : fst (H (K 62) 64)) → fst res′ (fst pr′ z) ≡ z
    section′ = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)

    projected : (z : fst (H (K 62) 64)) → fst read′ (fst pr′ z) ≡ fst g z
    projected = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)

    killed : (y : fst (H target 64)) → fst read′ y ≡ O.0g
    killed y = sym (O.+IdR _) ∙ cong₂ O._+_ refl (sym (projected x ∙ zero-first x))
      ∙ sym (pres· (snd read′) y (fst pr′ x))
      ∙ cong (fst read′) (Q.Connected.detects c (y V₆₄.+ fst pr′ x)
         (pres· (snd res′) y (fst pr′ x)
           ∙ cong₂ X₆₄._+_ refl (section′ x) ∙ At.red-two (K 62) 64 x))
      ∙ pres1 (snd read′)
      where
      x : fst (H (K 62) 64)
      x = fst res′ y
  module A₆₂ = TowerProbeRange.S.Range 62 (39 , refl) using (onto)
  module A₆₄ = TowerProbeRange.S.Range 64 (37 , refl) using (from-target)

abstract
  pull62 : (x : fst (H V′ 62)) → T.∥ Σ[ y ∈ fst (H (K 51) 62) ] coHomFun∙ 62 j y ≡ x ∥₁
  pull62 = A₆₂.onto independent

  injective64 : (x : fst (H (K 51) 64)) → coHomFun∙ 64 j x ≡ 0ₕ∙ 64 → x ≡ 0ₕ∙ 64
  injective64 x p = T.rec (squash₂ _ _) (λ { (v , t) → sym t ∙ killed v }) (A₆₄.from-target x p)
